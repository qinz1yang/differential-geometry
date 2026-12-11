module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.WholeBallRecentring
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace FILL910

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_shi_whole_ball_bound_of_order_le (N : ℕ) {τ C₀ : ℝ} (hτ : 0 < τ)
    (hC₀ : 0 < C₀) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)), IsSolutionOn S D →
      ∀ {t s : ℝ}, 0 < s →
      Icc (t - τ * s ^ 2) t ⊆ D.carrier → Ioo (t - τ * s ^ 2) t ⊆ D.regular →
      ∀ p : M, IsCompact (riemannianClosedBallOf (S.metric t) p (3 * s / 2)) →
      (∀ u ∈ Icc (t - τ * s ^ 2) t,
        ∀ y ∈ riemannianClosedBallOf (S.metric t) p (3 * s / 2),
          curvDerivNormSq (I := I) 0 (S.metric u) y ≤ (C₀ / s ^ 2) ^ 2) →
      ∀ m ≤ N, ∀ q ∈ riemannianBallOf (S.metric t) p s,
        curvDerivNorm (I := I) m (S.metric t) q ≤ B / s ^ (m + 2) := by
  let c : ℕ → ℝ := fun m =>
    shiLocalUniformBound (Module.finrank ℝ E) m (C₀ * τ / 2)
        (Real.sqrt C₀ / (8 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * (C₀ * τ / 2)))) *
      C₀ / Real.sqrt (τ / 2) ^ m
  have hc : ∀ m, 0 ≤ c m := fun m =>
    div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hC₀.le)
      (pow_nonneg (Real.sqrt_nonneg _) _)
  refine ⟨∑ i ∈ Finset.range (N + 1), c i, Finset.sum_nonneg fun i _ => hc i, ?_⟩
  intro D S hS t s hs hcarrier hregular p hcompact hcurv m hm q hq
  have h := shi_curvDerivNorm_le_on_ball_of_uniform_curvature_bound S hS hτ hs hC₀ hcarrier hregular p hcompact
    hcurv m q hq
  have hle : c m ≤ ∑ i ∈ Finset.range (N + 1), c i :=
    Finset.single_le_sum (fun i _ => hc i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  exact h.trans (div_le_div_of_nonneg_right hle (by positivity))

end FILL910
