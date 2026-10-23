import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopBallDefining
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopHandleDefining

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem loopBallDefining_raw {z : loopCircleBase}
    (hp : loopCircleSection z ∈ Set.range
      (standardLoopBallHandleCycle.ball ⟨0, standardLoopBallHandleCycle.len_pos⟩).map) :
    0 ≤ loopBallDefining z := by
  obtain ⟨x,hx⟩ := hp
  have hs : x.val ∈ loopActualBallChart.source := by
    rw [loopActualBallChart_source, Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt x.property (by norm_num)
  have he : loopActualBallChart x.val = loopCircleSection z :=
    (loopActualBallChart_ball x).trans hx
  have ht : loopCircleSection z ∈ loopActualBallChart.target :=
    he ▸ loopActualBallChart.map_source hs
  rw [loopBallDefining_target ht]
  have hi := loopActualBallChart.left_inv hs
  change loopActualBallChart.symm (loopActualBallChart x.val) = x.val at hi
  rw [← he,hi,loopBallProfile_small (le_trans x.property (by norm_num))]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr x.property)

theorem loopHandleDefining_raw {z : loopCircleBase}
    (hp : loopCircleSection z ∈ Set.range
      (standardLoopBallHandleCycle.handle ⟨0, standardLoopBallHandleCycle.len_pos⟩).map) :
    0 ≤ loopHandleDefining z := by
  obtain ⟨y,hy⟩ := hp
  let q : ModelSpace := (y.1.val,y.2.val)
  have hs : q ∈ loopActualHandleChart.source := by
    rw [loopActualHandleChart_source]
    change ‖y.1.val‖ < 13/10 ∧ -1/4 < y.2.val ∧ y.2.val < 5/4
    exact ⟨lt_of_le_of_lt y.1.property (by norm_num),
      lt_of_lt_of_le (by norm_num) y.2.property.1,
      lt_of_le_of_lt y.2.property.2 (by norm_num)⟩
  have he : loopActualHandleChart q = loopCircleSection z :=
    (loopActualHandleChart_handle y).trans hy
  have ht : loopCircleSection z ∈ loopActualHandleChart.target :=
    he ▸ loopActualHandleChart.map_source hs
  rw [loopHandleDefining_target ht]
  have hi := loopActualHandleChart.left_inv hs
  change loopActualHandleChart.symm (loopActualHandleChart q) = q at hi
  rw [← he,hi]
  change 0 ≤ loopHandleProfile ‖y.1.val‖ y.2.val
  rw [loopHandleProfile_middle (le_trans y.1.property (by norm_num))
    ⟨le_trans (by norm_num) y.2.property.1,le_trans y.2.property.2 (by norm_num)⟩]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr y.1.property)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
