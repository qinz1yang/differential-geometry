import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopHandleProfile
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopHandleSupport

set_option autoImplicit false
noncomputable section
open Set Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private theorem handleDefining_chart (y : ModelSpace) :
    loopHandleChart y = modelSphere.{0} 1 (zoneChartMap (1 / 16) 0 y) := by
  rw [loopHandleChart, modelHandleChart_apply]
  have hb : modelBase (0 : Fin 1) = 0 := by norm_num [modelBase]
  rw [hb, zoneSphere]

private theorem handleDefining_model_bound {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) : ‖(zoneChartMap (1 / 16) 0 y).1‖ ^ 2 ≤ 2 := by
  rw [loopHandleChart_source] at hy
  have hm := zoneChartMap_mem_modelSlab (by norm_num1 : 0 < (1 / 16 : ℝ))
    (by norm_num1 : (1 / 16 : ℝ) ≤ 1 / 8) Nat.one_pos 0 hy
  calc
    ‖(zoneChartMap (1 / 16) 0 y).1‖ ^ 2 ≤ (13 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hm.1.le 2
    _ ≤ 2 := by norm_num1

private theorem handleDefining_axis {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (he : y.1 = 0) :
    sphereFirst (loopHandleChart y) = 0 := by
  rw [handleDefining_chart, sphereFirst_modelSphere 1 (handleDefining_model_bound hy),
    zoneChartMap_apply]
  have hzero : modelFirst (0 : ModelPlane) = 0 := by simp [modelFirst, modelPlaneComplex]
  rw [he, smul_zero, hzero]

private theorem handleInverse_first_nonzero {z : loopCircleBase}
    (ht : loopCircleSection z ∈ loopHandleChart.target) :
    (loopHandleChart.symm (loopCircleSection z)).1 ≠ 0 := by
  intro he
  have hy := loopHandleChart.symm.map_source ht
  have hc := handleDefining_axis hy he
  have hr := loopHandleChart.right_inv ht
  change loopHandleChart (loopHandleChart.symm (loopCircleSection z)) =
    loopCircleSection z at hr
  exact loopCircleSection_domain z (hr ▸ hc)

def loopHandleDefining (z : loopCircleBase) : ℝ := by
  classical
  exact if loopCircleSection z ∈ loopHandleChart.target then
    loopHandleProfile ‖(loopHandleChart.symm (loopCircleSection z)).1‖
      (loopHandleChart.symm (loopCircleSection z)).2 else -1

theorem loopHandleDefining_target {z : loopCircleBase}
    (ht : loopCircleSection z ∈ loopHandleChart.target) :
    loopHandleDefining z = loopHandleProfile ‖(loopHandleChart.symm (loopCircleSection z)).1‖
      (loopHandleChart.symm (loopCircleSection z)).2 := by
  simp only [loopHandleDefining, ite_eq_left ht]

theorem loopHandleDefining_outside {z : loopCircleBase} (hz : z ∉ loopHandleBaseSupport) :
    loopHandleDefining z = -1 := by
  by_cases ht : loopCircleSection z ∈ loopHandleChart.target
  · exact (loopHandleDefining_target ht).trans (loopHandleProfile_outer (loopHandleInverse_outside hz ht))
  · simp only [loopHandleDefining, ite_eq_right ht]

theorem loopHandleDefining_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ loopHandleDefining := by
  intro z
  by_cases ht : loopCircleSection z ∈ loopHandleChart.target
  · have hi := (loopHandleChart.symm.contMDiffOn_toFun.contMDiffAt
      (loopHandleChart.open_target.mem_nhds ht)).comp z
      loopCircleSection_smooth.contMDiffAt
    have hfst := (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ModelSpace → ModelPlane))
      |>.contMDiff.contMDiffAt.comp z hi
    have hn := (contDiffAt_norm ℝ (handleInverse_first_nonzero ht)).contMDiffAt.comp z hfst
    have htime := (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ModelSpace → ℝ))
      |>.contMDiff.contMDiffAt.comp z hi
    have hp := loopHandleProfile_smooth.contDiffAt.contMDiffAt.comp z
      (hn.prodMk_space htime)
    exact hp.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((loopHandleChart.open_target.preimage
        loopCircleSection_smooth.continuous).mem_nhds ht) fun y hy =>
        loopHandleDefining_target hy)
  · have hz : z ∉ loopHandleBaseSupport := fun hz => ht (loopHandleBaseSupport_target hz)
    exact (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (loopHandleBaseSupport_closed.isOpen_compl.mem_nhds hz)
        fun y hy => loopHandleDefining_outside hy)

theorem loopHandleDefining_rim (b : Bool) {v : ℝ × ℝ} (hv : v ∈ rimBox 2) :
    loopHandleDefining (loopBaseCorner b v) = -v.1 := by
  have ht : loopCircleSection (loopBaseCorner b v) ∈ loopHandleChart.target :=
    (loopCircleSection_rim b hv).symm ▸ loopHandleChart_rim b 1 hv
  rw [loopHandleDefining_target ht, loopCircleSection_rim b hv,
    loopHandleChart_inverse_rim_norm b 1 hv, loopHandleChart_inverse_rim_time b 1 hv]
  exact loopHandleProfile_rim b hv.1 hv.2

theorem loopHandleDefining_zero {z : loopCircleBase} : loopHandleDefining z = 0 ↔
    loopCircleSection z ∈ loopHandleChart.target ∧ loopHandleProfile
      ‖(loopHandleChart.symm (loopCircleSection z)).1‖
      (loopHandleChart.symm (loopCircleSection z)).2 = 0 := by
  by_cases ht : loopCircleSection z ∈ loopHandleChart.target
  · simp only [loopHandleDefining_target ht, ht, true_and]
  · simp only [loopHandleDefining, ht, false_and]
    norm_num

theorem loopHandleDefining_zero_bounds {z : loopCircleBase} (hz : loopHandleDefining z = 0) :
    ‖(loopHandleChart.symm (loopCircleSection z)).1‖ ≤ 1 ∧
    -3 / 16 < (loopHandleChart.symm (loopCircleSection z)).2 ∧
    (loopHandleChart.symm (loopCircleSection z)).2 < 19 / 16 :=
  loopHandleProfile_zero_bounds (loopHandleDefining_zero.mp hz).2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
