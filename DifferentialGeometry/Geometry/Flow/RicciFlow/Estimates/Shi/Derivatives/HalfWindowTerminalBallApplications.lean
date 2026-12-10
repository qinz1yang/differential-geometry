module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.HalfWindowTerminalBall
public import DifferentialGeometry.Topology.ThreeManifold.TracedRegionShiWholeBall
public import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

theorem exists_half_window_curvDerivNorm_bound_on_ball {τ K ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
        (g : SmoothRiemannianMetric ThreeModel M) (W : Opens M)
        (h : ℝ → SmoothRiemannianMetric ThreeModel W) (y : M),
        IsSolutionOn ({ metric := h } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := W)) (Analysis.TimeInterval.RealTimeInterval.closed (-τ) 0 (neg_nonpos.mpr hτ.le)) →
        h 0 = g.restrictOpen W →
        (∀ s ∈ Icc (-τ) 0, ∀ x : W, curvDerivNormSq 0 (h s) x ≤ K ^ 2) →
        riemannianClosedBallOf g y (ρ + 1) ⊆ W →
        ∀ m : ℕ, ∀ s ∈ Icc (-(τ / 2)) 0, ∀ x : W, (x : M) ∈ riemannianClosedBallOf g y ρ →
          curvDerivNorm m (h s) x ≤ B m := by
  obtain ⟨B, hB0, hB⟩ := exists_half_window_curvDerivNorm_bound.{u} (K := K) hτ one_pos
  refine ⟨B, hB0, ?_⟩
  intro M _ _ _ _ _ g W h y hsol h0 hcurv hsub m s hs x hx
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen ThreeModel W.isOpen)
  have hcpt : IsCompact (riemannianClosedBallOf (h 0) x 1) := by
    rw [h0]
    exact isCompact_riemannianClosedBallOf_restrictOpen_of_subset g W x 1
      ((riemannianClosedBallOf_subset_of_add_radius_le g hρ zero_le_one le_rfl hx).trans hsub)
  exact hB h hsol x hcpt (fun s' hs' z _ => hcurv s' hs' z) m s hs

end FILL910
