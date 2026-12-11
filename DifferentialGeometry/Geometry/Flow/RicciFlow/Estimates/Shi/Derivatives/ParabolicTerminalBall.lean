module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.ClosedWindow
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

open Set DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem shi_curvDerivNorm_parabolicClosedWindow_on_terminal_ball
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {T Q θ K r : ℝ} (hQ : 0 < Q) (hθ : 0 < θ)
    (hK : 0 < K) (hr : 0 < r)
    (hcarrier : Icc (T - θ / Q) T ⊆ D.carrier)
    (hregular : Ioo (T - θ / Q) T ⊆ D.regular)
    (p : M) (hcompact : IsCompact (riemannianClosedBallOf (S.metric T) p
      (r / Real.sqrt Q)))
    (hcurv : ∀ t ∈ Icc (T - θ / Q) T,
      ∀ x ∈ riemannianClosedBallOf (S.metric T) p (r / Real.sqrt Q),
        curvDerivNormSq 0 (S.metric t) x ≤ (K * Q) ^ 2) :
    let S₀ := parabolicSolution S T Q hQ
    IsSolutionOn S₀ (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧
      IsCompact (riemannianClosedBallOf (S₀.metric 0) p r) ∧
      (∀ s ∈ Icc (-θ) 0, ∀ x ∈ riemannianClosedBallOf (S₀.metric 0) p r,
        curvDerivNormSq 0 (S₀.metric s) x ≤ K ^ 2) ∧
      ∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0,
        ∀ x ∈ riemannianClosedBallOf (S₀.metric 0) p (r / 4),
          curvDerivNorm m (S₀.metric s) x ≤
            shiLocalUniformBound (Module.finrank ℝ E) m (K * (θ / 4))
              ((r / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * θ))) *
                Real.sqrt K /
                  (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * (θ / 4)))) *
                K / Real.sqrt (θ / 4) ^ m := by
  let S₀ := parabolicSolution S T Q hQ
  have hsol : IsSolutionOn S₀ _ := isSolutionOn_parabolicClosedWindow S hS hQ hθ.le
    hcarrier hregular
  have hball : riemannianClosedBallOf (S₀.metric 0) p r =
      riemannianClosedBallOf (S.metric T) p (r / Real.sqrt Q) := by
    change riemannianClosedBallOf
      ((parabolicSolution S T Q hQ).metric 0) p r = _
    rw [parabolicSolution_metric_apply_zero]
    have hh := riemannianClosedBallOf_scaleMetric Q hQ (S.metric T) p (r / Real.sqrt Q)
    have heq : Real.sqrt Q * (r / Real.sqrt Q) = r := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hQ)]
    rwa [heq] at hh
  have hcpt : IsCompact (riemannianClosedBallOf (S₀.metric 0) p r) :=
    hball.symm ▸ hcompact
  have hbound : ∀ s ∈ Icc (-θ) 0,
      ∀ x ∈ riemannianClosedBallOf (S₀.metric 0) p r,
        curvDerivNormSq 0 (S₀.metric s) x ≤ K ^ 2 := by
    intro s hs x hx
    have ht : T + s / Q ∈ Icc (T - θ / Q) T := by
      have hlo := div_le_div_of_nonneg_right hs.1 hQ.le
      have hhi := div_le_div_of_nonneg_right hs.2 hQ.le
      simp only [neg_div, zero_div] at hlo hhi
      constructor <;> linarith
    have hh := hcurv (T + s / Q) ht x (hball ▸ hx)
    change curvDerivNormSq 0 (scaleMetric Q hQ (S.metric (T + s / Q))) x ≤ _
    rw [curvDerivNormSq_scaleMetric]
    calc Q⁻¹ ^ (0 + 2) * curvDerivNormSq 0 (S.metric (T + s / Q)) x
        ≤ Q⁻¹ ^ (0 + 2) * (K * Q) ^ 2 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = K ^ 2 := by
        norm_num only [Nat.zero_add]
        field_simp [hQ.ne']
  refine ⟨hsol, hcpt, hbound, ?_⟩
  have hh := shi_curvDerivNorm_on_terminal_ball S₀ hsol (neg_lt_zero.mpr hθ) hK hr
    Subset.rfl Subset.rfl p hcpt hbound
  simpa only [zero_sub, neg_neg, neg_add_rev, zero_add, add_zero, neg_div] using hh

end DifferentialGeometry.RicciFlow
