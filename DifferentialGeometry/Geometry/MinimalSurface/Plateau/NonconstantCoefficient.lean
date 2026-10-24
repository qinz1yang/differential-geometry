import DifferentialGeometry.Geometry.Metric.ZeroDerivative
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricCoefficient
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
import DifferentialGeometry.Geometry.MinimalSurface.ConformalCoefficient

noncomputable section

open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

theorem SmoothDiskExtension.exists_pos_coefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : SmoothDiskExtension (E := E) u U)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z)
    (hnon : ¬ ∃ c : M, ∀ z : closedDisk, u z = c) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, 0 < diskMapConformalCoefficient g U z := by
  by_contra hpos
  push Not at hpos
  obtain ⟨heq, N, hN, hDN, hU⟩ := hu
  have hU1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 U (Metric.ball (0 : ℂ) 1) :=
    (hU.mono (Metric.ball_subset_closedBall.trans hDN)).of_le (by simp)
  have hzero : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskMapConformalCoefficient g U z = 0 := fun z hz =>
    le_antisymm (hpos z hz) (diskMapConformalCoefficient_nonneg g U z)
  obtain ⟨c, hconst⟩ := eq_of_conformalCoefficient_eq_zero g Metric.isOpen_ball
    (convex_ball (0 : ℂ) 1) hU1 hconf hzero
  have hclosed : EqOn U (fun _ => c) (Metric.closedBall (0 : ℂ) 1) :=
    hconst.of_subset_closure (hU.continuousOn.mono hDN) continuousOn_const
      Metric.ball_subset_closedBall (by rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)])
  exact hnon ⟨c, fun z => (heq z).symm.trans (hclosed z.property)⟩

end DifferentialGeometry.Geometry
