module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopCircleSection
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopArcOrbit
public import DifferentialGeometry.Topology.ThreeManifold.SolidTorus.CliffordModel

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.SolidTorus
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem loopHandleChart_eq_modelSphere (y : ModelSpace) :
    loopHandleChart y = cliffordParametrization.{0} 1 (zoneChartMap (1 / 16) 0 y) := by
  rw [loopHandleChart, modelHandleChart_apply]
  have hb : modelBase (0 : Fin 1) = 0 := by norm_num [modelBase]
  rw [hb, zoneSphere]

theorem norm_zoneChartMap_sq_le_two {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) : ‖(zoneChartMap (1 / 16) 0 y).1‖ ^ 2 ≤ 2 := by
  rw [loopHandleChart_source] at hy
  have hm := zoneChartMap_mem_modelSlab (by norm_num : 0 < (1 / 16 : ℝ))
    (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) (by norm_num : 0 < (1 : ℕ)) 0 hy
  have hn := norm_nonneg (zoneChartMap (1 / 16) 0 y).1
  have h2 : ‖(zoneChartMap (1 / 16) 0 y).1‖ ^ 2 ≤ (13 / 10 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hn hm.1.le 2
  have h3 : ((13 : ℝ) / 10) ^ 2 ≤ 2 := by norm_num
  linarith

def loopHandleRotation (y : ModelSpace) (θ : Circle) : ModelSpace :=
  (‖y.1‖ • planeOfCircle θ, y.2)

theorem loopHandleRotation_norm (y : ModelSpace) (θ : Circle) :
    ‖(loopHandleRotation y θ).1‖ = ‖y.1‖ := by
  have hθ : ‖planeOfCircle θ‖ = 1 := by
    rw [planeOfCircle, LinearIsometryEquiv.norm_map, Circle.norm_coe]
  change ‖‖y.1‖ • planeOfCircle θ‖ = ‖y.1‖
  rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (norm_nonneg _)]

theorem loopHandleRotation_source {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (θ : Circle) :
    loopHandleRotation y θ ∈ loopHandleChart.source := by
  rw [loopHandleChart_source] at hy ⊢
  exact ⟨by rw [loopHandleRotation_norm]; exact hy.1, hy.2⟩

def handleOrbitAmplitude (y : ModelSpace) : ℝ :=
  (Real.sqrt 2)⁻¹ * zoneRatio (1 / 16) ‖y.1‖ (zoneHeight ‖y.1‖ y.2) * ‖y.1‖

private theorem handleOrbit_coord_nonzero {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (hd : loopHandleChart y ∈ loopCircleDomain) :
    y.1 ≠ 0 := by
  intro he
  apply hd
  rw [loopHandleChart_eq_modelSphere, sphereFirst_modelSphere 1 (norm_zoneChartMap_sq_le_two hy),
    zoneChartMap_apply]
  simp only [he, smul_zero, modelFirst, map_zero]

private theorem handleOrbit_amplitude_pos {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (hd : loopHandleChart y ∈ loopCircleDomain) :
    0 < handleOrbitAmplitude y := by
  have hq : y ∈ zoneDomain := by rwa [loopHandleChart_source] at hy
  have hh := zoneHeight_mem (norm_nonneg y.1) hq.1 hq.2.1 hq.2.2
  exact mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    (zoneRatio_pos (by norm_num) (by norm_num) (norm_nonneg _) hq.1 hh.1 hh.2))
    (norm_pos_iff.mpr (handleOrbit_coord_nonzero hy hd))

theorem loopHandleRotation_first {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (θ : Circle) :
    sphereFirst (loopHandleChart (loopHandleRotation y θ)) =
      handleOrbitAmplitude y • (θ : ℂ) := by
  rw [loopHandleChart_eq_modelSphere, sphereFirst_modelSphere 1
    (norm_zoneChartMap_sq_le_two (loopHandleRotation_source hy θ)), zoneChartMap_apply]
  simp only [loopHandleRotation_norm]
  change modelFirst (zoneRatio (1 / 16) ‖y.1‖ (zoneHeight ‖y.1‖ y.2) •
    (‖y.1‖ • planeOfCircle θ)) = _
  rw [modelFirst, map_smul, map_smul,
    show modelPlaneComplex (planeOfCircle θ) = (θ : ℂ) from
      LinearIsometryEquiv.symm_apply_apply _ _, smul_smul, smul_smul]
  rfl

theorem loopHandleRotation_second {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (θ : Circle) :
    sphereSecond (loopHandleChart (loopHandleRotation y θ)) =
      sphereSecond (loopHandleChart y) := by
  rw [loopHandleChart_eq_modelSphere, loopHandleChart_eq_modelSphere,
    sphereSecond_modelSphere 1 (norm_zoneChartMap_sq_le_two (loopHandleRotation_source hy θ)),
    sphereSecond_modelSphere 1 (norm_zoneChartMap_sq_le_two hy)]
  have hn : ‖(zoneChartMap (1 / 16) 0 (loopHandleRotation y θ)).1‖ =
      ‖(zoneChartMap (1 / 16) 0 y).1‖ := by
    rw [norm_zoneChartMap_fst (by norm_num) (by norm_num) _
      (by rw [← loopHandleChart_source]; exact loopHandleRotation_source hy θ),
      norm_zoneChartMap_fst (by norm_num) (by norm_num) _
        (by rw [← loopHandleChart_source]; exact hy), loopHandleRotation_norm]
    rfl
  have hh : (zoneChartMap (1 / 16) 0 (loopHandleRotation y θ)).2 =
      (zoneChartMap (1 / 16) 0 y).2 := by
    simp only [zoneChartMap_apply, loopHandleRotation_norm]
    rfl
  simp only [modelSecond, hn, hh]

theorem loopHandleRotation_domain {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (hd : loopHandleChart y ∈ loopCircleDomain)
    (θ : Circle) : loopHandleChart (loopHandleRotation y θ) ∈ loopCircleDomain := by
  change sphereFirst _ ≠ 0
  rw [loopHandleRotation_first hy θ]
  exact smul_ne_zero (handleOrbit_amplitude_pos hy hd).ne' (Circle.coe_ne_zero θ)

theorem loopHandleRotation_section {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (hd : loopHandleChart y ∈ loopCircleDomain) :
    loopCircleSection (loopCircleProjection ⟨loopHandleChart y, hd⟩) =
      loopHandleChart (loopHandleRotation y 1) := by
  let z := loopCircleProjection ⟨loopHandleChart y, hd⟩
  have he : loopCircleCoordinates.symm (loopHandleChart (loopHandleRotation y 1)) =
      (z.val, (1 : Circle)) := by
    rw [loopCircleCoordinates_inverse]
    apply Prod.ext
    · rw [loopHandleRotation_second hy 1]
      exact (loopCircleProjection_val ⟨loopHandleChart y, hd⟩).symm
    · rw [loopHandleRotation_first hy 1, unitOf_smul (handleOrbit_amplitude_pos hy hd)]
  have hs : loopCircleCoordinates.symm (loopCircleSection z) = (z.val, 1) := loopCircleCoordinates.left_inv z.property
  have hh := congrArg loopCircleCoordinates (hs.trans he.symm)
  exact (loopCircleCoordinates.right_inv (loopCircleSection_domain z)).symm.trans
    (hh.trans (loopCircleCoordinates.right_inv (loopHandleRotation_domain hy hd 1)))

theorem loopHandleRotation_inverse_norm {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (hd : loopHandleChart y ∈ loopCircleDomain) :
    ‖(loopHandleChart.symm (loopCircleSection
      (loopCircleProjection ⟨loopHandleChart y, hd⟩))).1‖ = ‖y.1‖ := by
  rw [loopHandleRotation_section hy hd]
  have hh := loopHandleChart.left_inv (loopHandleRotation_source hy 1)
  change loopHandleChart.symm (loopHandleChart (loopHandleRotation y 1)) = _ at hh
  rw [hh, loopHandleRotation_norm]

theorem loopHandleRotation_inverse_time {y : ModelSpace}
    (hy : y ∈ loopHandleChart.source) (hd : loopHandleChart y ∈ loopCircleDomain) :
    (loopHandleChart.symm (loopCircleSection
      (loopCircleProjection ⟨loopHandleChart y, hd⟩))).2 = y.2 := by
  rw [loopHandleRotation_section hy hd]
  have hh := loopHandleChart.left_inv (loopHandleRotation_source hy 1)
  change loopHandleChart.symm (loopHandleChart (loopHandleRotation y 1)) = _ at hh
  rw [hh]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
