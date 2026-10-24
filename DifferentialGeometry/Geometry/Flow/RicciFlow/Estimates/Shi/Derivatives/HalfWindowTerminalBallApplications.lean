import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.HalfWindowTerminalBall
import DifferentialGeometry.Topology.ThreeManifold.TracedRegionShiWholeBall
import DifferentialGeometry.Analysis.TimeInterval
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Topology.Homotopy.LoopModel
import DifferentialGeometry.Topology.Manifold.Background
import DifferentialGeometry.Topology.SigmaCompactOpen

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness

theorem exists_half_window_curvDerivNorm_bound_on_ball {τ K ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
        (g : SmoothRiemannianMetric ThreeModel M) (W : Opens M)
        (h : ℝ → SmoothRiemannianMetric ThreeModel W) (y : M),
        IsSolutionOn ({ base.metric := h } : SolutionOn (I := ThreeModel) (M := W)
          (RealTimeInterval.closed (-τ) 0 (neg_nonpos.mpr hτ.le))) →
        h 0 = g.restrictOpen W →
        (∀ s ∈ Icc (-τ) 0, ∀ x : W, curvDerivNormSq 0 (h s) x ≤ K ^ 2) →
        riemannianClosedBallOf g y (ρ + 1) ⊆ W →
        ∀ m : ℕ, ∀ s ∈ Icc (-(τ / 2)) 0, ∀ x : W, (x : M) ∈ riemannianClosedBallOf g y ρ →
          curvDerivNorm m (h s) x ≤ B m := by
  obtain ⟨B, hB0, hB⟩ := exists_half_window_curvDerivNorm_bound.{u} (K := K) hτ one_pos
  refine ⟨B, hB0, ?_⟩
  intro M _ _ _ _ _ g W h y hsol h0 hcurv hsub m s hs x hx
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel W.isOpen)
  have hcpt : IsCompact (riemannianClosedBallOf (h 0) x 1) := by
    rw [h0]
    exact isCompact_riemannianClosedBallOf_restrictOpen_of_subset g W x 1
      ((riemannianClosedBallOf_subset_of_add_radius_le g hρ zero_le_one le_rfl hx).trans hsub)
  exact hB h hsol x hcpt (fun s' hs' z _ => hcurv s' hs' z) m s hs

end FILL910
