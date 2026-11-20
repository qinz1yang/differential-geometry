module

public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Collar

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.BallChart

theorem nonempty_interior {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (c : BallChart 3 (𝓡 3) M) :
    Nonempty c.interior := by
  classical
  let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨⟨c.chart ((2 : ℝ) • (z : EuclideanSpace ℝ (Fin 3))), ?_⟩⟩
  rw [BallChart.mem_interior]
  rintro ⟨w, hw, hweq⟩
  have h2z : (2 : ℝ) • (z : EuclideanSpace ℝ (Fin 3)) ∈ c.chart.source := by
    refine c.closedBall_subset_source ?_
    rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial z (by norm_num)]
  have hws : w ∈ c.chart.source := c.closedBall_one_subset_source hw
  have hzw : w = (2 : ℝ) • (z : EuclideanSpace ℝ (Fin 3)) :=
    c.chart.toPartialEquiv.injOn hws h2z hweq
  have hnorm : ‖w‖ = (2 : ℝ) := by
    rw [hzw, BallChart.norm_radial z (by norm_num)]
  have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  linarith

end DifferentialGeometry.Topology.BallChart
