module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
public import DifferentialGeometry.Topology.Manifold.Background
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

section HalfWindow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem shi_curvDerivNorm_half_window
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b τ K r₀ : ℝ} (hτ : 0 < τ) (hK : 0 < K) (hr₀ : 0 < r₀)
    (hcarrier : Icc (b - τ) b ⊆ D.carrier) (hregular : Ioo (b - τ) b ⊆ D.regular)
    (x : M) (hcompact : IsCompact (riemannianClosedBallOf (S.metric b) x r₀))
    (hcurv : ∀ s ∈ Icc (b - τ) b, ∀ y ∈ riemannianClosedBallOf (S.metric b) x r₀,
      curvDerivNormSq (I := I) 0 (S.metric s) y ≤ K ^ 2) (m : ℕ) :
    ∀ s ∈ Icc (b - τ / 2) b,
      curvDerivNorm (I := I) m (S.metric s) x ≤
        shiLocalUniformBound (Module.finrank ℝ E) m (K * (τ / 4))
            ((r₀ / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * τ))) * Real.sqrt K /
              (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * (τ / 4)))) *
          K / Real.sqrt (τ / 4) ^ m := by
  intro s hs
  have hab : b - τ < b := by linarith
  have key := shi_curvDerivNorm_on_terminal_ball S hS (a := b - τ) (b := b) hab hK hr₀
    hcarrier hregular x hcompact hcurv
  dsimp only at key
  have h1 : b - (b - τ) = τ := by ring
  have h2 : (b - τ + b) / 2 = b - τ / 2 := by ring
  have hx : x ∈ riemannianClosedBallOf (S.metric b) x (r₀ / 4) := by
    rw [riemannianClosedBallOf, mem_ofPred_eq, riemannianEDistOf_self]
    exact bot_le
  have hb := key m s (by rw [h2]; exact hs) x hx
  rw [h1] at hb
  exact hb

end HalfWindow

theorem exists_half_window_curvDerivNorm_bound {τ K r₀ : ℝ} (hτ : 0 < τ) (hr₀ : 0 < r₀) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M),
        IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) (Analysis.TimeInterval.RealTimeInterval.closed (-τ) 0 (neg_nonpos.mpr hτ.le)) →
        ∀ x : M, IsCompact (riemannianClosedBallOf (g 0) x r₀) →
        (∀ s ∈ Icc (-τ) 0, ∀ y ∈ riemannianClosedBallOf (g 0) x r₀,
          curvDerivNormSq 0 (g s) y ≤ K ^ 2) →
        ∀ m : ℕ, ∀ s ∈ Icc (-(τ / 2)) 0, curvDerivNorm m (g s) x ≤ B m := by
  have hK' : 0 < |K| + 1 := by positivity
  refine ⟨fun m => shiLocalUniformBound (Module.finrank ℝ ThreeSpace) m ((|K| + 1) * (τ / 4))
      ((r₀ / (4 * Real.exp ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * (|K| + 1) * τ))) *
          Real.sqrt (|K| + 1) /
        (4 * Real.exp ((Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * (|K| + 1) * (τ / 4)))) *
      (|K| + 1) / Real.sqrt (τ / 4) ^ m, fun m => ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK'.le)
      (pow_nonneg (Real.sqrt_nonneg _) _)
  intro M _ _ _ _ _ g hsol x hcompact hcurv m s hs
  have hKK : K ^ 2 ≤ (|K| + 1) ^ 2 := by
    rw [← sq_abs K]
    exact pow_le_pow_left₀ (abs_nonneg K) (by linarith) 2
  have h0 : (0 : ℝ) - τ = -τ := by ring
  exact shi_curvDerivNorm_half_window ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) hsol (b := 0) hτ hK' hr₀
    (fun v hv => ⟨by linarith [hv.1], hv.2⟩) (fun v hv => ⟨by linarith [hv.1], hv.2⟩) x
    hcompact (fun v hv y hy => (hcurv v ⟨by linarith [hv.1], hv.2⟩ y hy).trans hKK) m s
    ⟨by linarith [hs.1], hs.2⟩

end FILL910
