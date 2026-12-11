module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialHeightLayout

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
local instance radialRimBaseCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialRimBase_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialRimSeam (c : Circle) : RadialEdgeBundle.radialNegativeSeam :=
  ⟨((1, c), -(3 / 4 : ℝ)), by constructor <;> norm_num⟩

theorem radialRimSeam_smooth : ContMDiff (𝓡 1) signedCollarModel ∞ radialRimSeam := by
  apply (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    RadialEdgeBundle.radialNegativeSeam radialRimSeam).mp
  exact (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const

def radialRimCarrier (c : Circle) : carrier.Carrier :=
  RadialEdgeBundle.negativeSeamToCarrier (radialRimSeam c)

theorem radialRimCarrier_height (c : Circle) : height (radialRimCarrier c) =
    -(3 / 4 : ℝ) := RadialEdgeBundle.height_negativeSeam _

def radialRimPoint (c : Circle) : radialCircleDomain :=
  ⟨radialRimCarrier c, by
    change -1 < height (radialRimCarrier c) ∧ height (radialRimCarrier c) < 0
    rw [radialRimCarrier_height]
    norm_num⟩

theorem radialRimPoint_smooth : ContMDiff (𝓡 1) (𝓡∂ 3) ∞ radialRimPoint := by
  apply (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    radialCircleDomain radialRimPoint).mp
  exact RadialEdgeBundle.negativeSeamToCarrier_smooth.comp radialRimSeam_smooth

def radialRimBase (c : Circle) : radialCircleBase := radialCircleProjection (radialRimPoint c)

theorem radialRimBase_smooth : ContMDiff (𝓡 1) (𝓡 2) ∞ radialRimBase :=
  radialCircleProjection_smooth.comp radialRimPoint_smooth

theorem radialRimBase_norm (c : Circle) : ‖(radialRimBase c).val.val‖ ^ 2 = (7 / 8 : ℝ) := by
  have hh := radialCircleProjection_height (radialRimPoint c)
  change height (radialRimCarrier c) = 1 - 2 * ‖(radialRimBase c).val.val‖ ^ 2 at hh
  rw [radialRimCarrier_height] at hh
  rw [eq_sub_iff_add_eq] at hh
  rw [add_comm] at hh
  rw [← sub_eq_add_neg] at hh
  rw [sub_eq_iff_eq_add] at hh
  rw [show (1 : ℝ) + 3 / 4 = 2 * (7 / 8) by norm_num] at hh
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hh

theorem radialRimBase_complex (c : Circle) :
    SolidTorus.modelPlaneComplex (radialRimBase c).val.val = seamSecond (-(3 / 4 : ℝ)) • (c : ℂ) := by
  rw [radialRimBase,
    show SolidTorus.modelPlaneComplex (radialCircleProjection (radialRimPoint c)).val.val =
        sphereSecond (radialRimPoint c).val.val from
      SolidTorus.modelPlaneComplex.apply_symm_apply _]
  change sphereSecond (cliffordSeamMap ((1, c), -(3 / 4 : ℝ))) = _
  exact sphereSecond_cliffordSeamMap _

theorem radialRimBase_cbase (c : Circle) : radialRimBase c ∈ radialCircleBundle.cbase := by
  change (3 / 4 : ℝ) ≤ ‖(radialRimBase c).val.val‖ ^ 2 ∧
    ‖(radialRimBase c).val.val‖ ^ 2 ≤ (7 / 8 : ℝ)
  rw [radialRimBase_norm]
  norm_num

theorem radial_projection_rim_iff {p : radialCircleDomain} {c : Circle} :
    radialCircleProjection p = radialRimBase c ↔
      height p.val = -(3 / 4 : ℝ) ∧ RadialEdgeBundle.edgeLongitude p.val = c := by
  constructor
  · intro hp
    have hh := radialCircleProjection_height p
    rw [hp, radialRimBase_norm] at hh
    have ht : height p.val = -(3 / 4 : ℝ) := hh.trans (by norm_num)
    refine ⟨ht, ?_⟩
    change unitOf (sphereSecond p.val.val) = c
    have hz : SolidTorus.modelPlaneComplex (radialCircleProjection p).val.val =
        sphereSecond p.val.val :=
      SolidTorus.modelPlaneComplex.apply_symm_apply _
    rw [hp, radialRimBase_complex] at hz
    rw [← hz]
    exact unitOf_smul (seamSecond_pos (by norm_num)) _
  · rintro ⟨ht, hc⟩
    have hmem : p.val.val ∈ cliffordSeamTarget :=
      ⟨(radialCircleToLoop p).property, sphereSecond_ne_zero_of_mem p.val.property⟩
    have hn := seamSecond_cliffordHeight hmem
    change seamSecond (height p.val) = ‖sphereSecond p.val.val‖ at hn
    rw [ht] at hn
    apply Subtype.ext
    apply Subtype.ext
    apply SolidTorus.modelPlaneComplex.injective
    rw [show SolidTorus.modelPlaneComplex (radialCircleProjection p).val.val =
        sphereSecond p.val.val from SolidTorus.modelPlaneComplex.apply_symm_apply _,
      radialRimBase_complex]
    rw [hn]
    rw [← hc]
    change sphereSecond p.val.val = ‖sphereSecond p.val.val‖ •
      (unitOf (sphereSecond p.val.val) : ℂ)
    exact (norm_smul_unitOf (sphereSecond p.val.val)).symm

theorem radial_rim_fibre (c : Circle) : RadialEdgeBundle.radialEdgeBundle.rim c =
    radialCircleBundle.fibre (radialRimBase c) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have ht : height q.val = -(3 / 4 : ℝ) := hq.2
    have hc : RadialEdgeBundle.edgeLongitude q.val = c := hq.1
    have hd : q.val ∈ radialCircleDomain := by
      change -1 < height q.val ∧ height q.val < 0
      rw [ht]
      norm_num
    refine ⟨⟨q.val, hd⟩, ?_, rfl⟩
    exact (radial_projection_rim_iff (p := ⟨q.val, hd⟩) (c := c)).mpr ⟨ht, hc⟩
  · rintro ⟨q, hq, rfl⟩
    have hp : radialCircleProjection q = radialRimBase c := hq
    obtain ⟨ht, hc⟩ := (radial_projection_rim_iff (p := q) (c := c)).mp hp
    have hd : q.val ∈ radialCarrierInterior := by
      change height q.val < 0
      rw [ht]
      norm_num
    exact ⟨⟨q.val, hd⟩, ⟨hc, ht⟩, rfl⟩

theorem radial_vertical_height : RadialEdgeBundle.radialEdgeBundle.vertical =
    {p : carrier.Carrier | height p = -(3 / 4 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq.2
  · intro hp
    change height p = -(3 / 4 : ℝ) at hp
    have hn : p ∈ radialCarrierInterior := by
      change height p < 0
      rw [hp]
      norm_num
    exact ⟨⟨p, hn⟩, ⟨mem_univ _, hp⟩, rfl⟩

theorem radial_edge_region : RadialEdgeBundle.radialEdgeBundle.edgePiece ∩ radialCircleBundle.region =
    RadialEdgeBundle.radialEdgeBundle.vertical := by
  rw [radial_edge_height, radialCircleBundle_region, radial_vertical_height]
  ext p
  constructor
  · intro hp
    exact le_antisymm hp.1 hp.2.1
  · intro hp
    change height p = -(3 / 4 : ℝ) at hp
    change height p ≤ -(3 / 4 : ℝ) ∧
      -(3 / 4 : ℝ) ≤ height p ∧ height p ≤ -(1 / 2 : ℝ)
    rw [hp]
    norm_num

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
