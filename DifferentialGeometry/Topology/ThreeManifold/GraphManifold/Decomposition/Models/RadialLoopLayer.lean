module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialCircleRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeBundle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEmptyHandleLayers
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Stratification

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
local instance radialLoopBaseCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialLoopBase_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialLoopSeam (c : Circle) : RadialEdgeBundle.radialNegativeSeam :=
  ⟨((1, c), -(1 / 2 : ℝ)), by constructor <;> norm_num⟩

theorem radialLoopSeam_smooth : ContMDiff (𝓡 1) signedCollarModel ∞ radialLoopSeam := by
  apply (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    RadialEdgeBundle.radialNegativeSeam radialLoopSeam).mp
  exact (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const

def radialLoopCarrier (c : Circle) : carrier.Carrier :=
  RadialEdgeBundle.negativeSeamToCarrier (radialLoopSeam c)

theorem radialLoopCarrier_height (c : Circle) : height (radialLoopCarrier c) =
    -(1 / 2 : ℝ) := RadialEdgeBundle.height_negativeSeam _

def radialLoopPoint (c : Circle) : radialCircleDomain :=
  ⟨radialLoopCarrier c, by
    change -1 < height (radialLoopCarrier c) ∧ height (radialLoopCarrier c) < 0
    rw [radialLoopCarrier_height]
    norm_num⟩

theorem radialLoopPoint_smooth : ContMDiff (𝓡 1) (𝓡∂ 3) ∞ radialLoopPoint := by
  apply (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
    radialCircleDomain radialLoopPoint).mp
  exact RadialEdgeBundle.negativeSeamToCarrier_smooth.comp radialLoopSeam_smooth

def radialLoopBase (c : Circle) : radialCircleBase := radialCircleProjection (radialLoopPoint c)

theorem radialLoopBase_smooth : ContMDiff (𝓡 1) (𝓡 2) ∞ radialLoopBase :=
  radialCircleProjection_smooth.comp radialLoopPoint_smooth

theorem radialLoopBase_norm (c : Circle) : ‖(radialLoopBase c).val.val‖ ^ 2 = (3 / 4 : ℝ) := by
  have hh := radialCircleProjection_height (radialLoopPoint c)
  change height (radialLoopCarrier c) = 1 - 2 * ‖(radialLoopBase c).val.val‖ ^ 2 at hh
  rw [radialLoopCarrier_height] at hh
  linarith

theorem radialLoopBase_complex (c : Circle) :
    SolidTorus.modelPlaneComplex (radialLoopBase c).val.val = seamSecond (-(1 / 2 : ℝ)) • (c : ℂ) := by
  rw [radialLoopBase,
    show SolidTorus.modelPlaneComplex (radialCircleProjection (radialLoopPoint c)).val.val =
        sphereSecond (radialLoopPoint c).val.val from
      SolidTorus.modelPlaneComplex.apply_symm_apply _]
  change sphereSecond (cliffordSeamMap ((1, c), -(1 / 2 : ℝ))) = _
  exact sphereSecond_cliffordSeamMap _

theorem radialLoopBase_cbase (c : Circle) : radialLoopBase c ∈ radialCircleBundle.cbase := by
  change (3 / 4 : ℝ) ≤ ‖(radialLoopBase c).val.val‖ ^ 2 ∧
    ‖(radialLoopBase c).val.val‖ ^ 2 ≤ (7 / 8 : ℝ)
  rw [radialLoopBase_norm]
  norm_num

theorem radialLoopBase_defining (c : Circle) : radialCircleDefining (0 : Fin 2)
    (radialLoopBase c) = 0 := by
  change (3 / 4 : ℝ) - ‖(radialLoopBase c).val.val‖ ^ 2 = 0
  rw [radialLoopBase_norm]
  ring

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
attribute [local instance] finrank_real_complex_fact'

def radialLoopScale : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun z := seamSecond (-(1 / 2 : ℝ)) • z
  invFun z := (seamSecond (-(1 / 2 : ℝ)))⁻¹ • z
  left_inv z := by
    change (seamSecond (-(1 / 2 : ℝ)))⁻¹ • (seamSecond (-(1 / 2 : ℝ)) • z) = z
    rw [smul_smul, inv_mul_cancel₀ (seamSecond_pos (by norm_num)).ne', one_smul]
  right_inv z := by
    change seamSecond (-(1 / 2 : ℝ)) • ((seamSecond (-(1 / 2 : ℝ)))⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ (seamSecond_pos (by norm_num)).ne', one_smul]
  contMDiff_toFun := (contDiff_const_smul (seamSecond (-(1 / 2 : ℝ)))).contMDiff
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : ℂ => (seamSecond (-(1 / 2 : ℝ)))⁻¹ • z)
    exact (contDiff_const_smul ((seamSecond (-(1 / 2 : ℝ)))⁻¹)).contMDiff

def radialBaseComplex (b : radialCircleBase) : ℂ := SolidTorus.modelPlaneComplex b.val.val

theorem radialBaseComplex_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ radialBaseComplex :=
  SolidTorus.modelPlaneComplex.contDiff.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_subtype_val)

theorem radialBaseComplex_embedding : Topology.IsEmbedding radialBaseComplex :=
  SolidTorus.modelPlaneComplex.toHomeomorph.isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)

theorem radialLoop_complex_eq : radialBaseComplex ∘ radialLoopBase =
    radialLoopScale ∘ (fun c : Circle => (c : ℂ)) := by
  funext c
  exact radialLoopBase_complex c

theorem radialLoop_complex_embedding : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
    (radialBaseComplex ∘ radialLoopBase) := by
  have hs : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle => (c : ℂ)) :=
    isSmoothEmbedding_coe_sphere (E := ℂ) (n := 1)
  have hh := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp
    (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle => (c : ℂ)) hs radialLoopScale
  exact radialLoop_complex_eq.symm ▸ hh

theorem radialLoopBase_embedding : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ radialLoopBase := by
  have he : Topology.IsEmbedding radialLoopBase :=
    radialBaseComplex_embedding.of_comp_iff.mp radialLoop_complex_embedding.isEmbedding
  apply
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior
    (by simp) radialLoopBase_smooth he
  · intro c
    have hc := mfderiv_comp c
      (radialBaseComplex_smooth.mdifferentiableAt (by simp))
      (radialLoopBase_smooth.mdifferentiableAt (by simp))
    have hi := radialLoop_complex_embedding.isImmersion.mfderiv_injective (by simp) c
    have hj : Injective ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) radialBaseComplex (radialLoopBase c)).comp
        (mfderiv (𝓡 1) (𝓡 2) radialLoopBase c)) := hc ▸ hi
    exact Function.Injective.of_comp
      (f := fun v => (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) radialBaseComplex (radialLoopBase c)) v)
      (g := fun v => (mfderiv (𝓡 1) (𝓡 2) radialLoopBase c) v) hj
  · intro c
    exact BoundarylessManifold.isInteriorPoint

theorem radialLoopBase_range : range radialLoopBase =
    {b : radialCircleBase | ‖b.val.val‖ ^ 2 = (3 / 4 : ℝ)} := by
  ext b
  constructor
  · rintro ⟨c, rfl⟩
    exact radialLoopBase_norm c
  · intro hb
    change ‖b.val.val‖ ^ 2 = (3 / 4 : ℝ) at hb
    let z : ℂ := SolidTorus.modelPlaneComplex b.val.val
    have hn : ‖z‖ = Real.sqrt (3 / 4 : ℝ) := by
      rw [← hb, Real.sqrt_sq (norm_nonneg b.val.val)]
      exact SolidTorus.modelPlaneComplex.norm_map _
    have hr : seamSecond (-(1 / 2 : ℝ)) = Real.sqrt (3 / 4 : ℝ) := by
      rw [seamSecond, seamClamp_of_mem (by norm_num) (by norm_num)]
      norm_num
    refine ⟨unitOf z, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply SolidTorus.modelPlaneComplex.injective
    rw [radialLoopBase_complex, hr, ← hn]
    exact norm_smul_unitOf z

theorem radialLoopFace_eq : Subtype.val '' (radialCircleProjection ⁻¹' range radialLoopBase) =
    {p : carrier.Carrier | height p = -(1 / 2 : ℝ)} := by
  rw [radialLoopBase_range]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hn : ‖(radialCircleProjection q).val.val‖ ^ 2 = (3 / 4 : ℝ) := hq
    have hh := radialCircleProjection_height q
    change height q.val = -(1 / 2 : ℝ)
    rw [hn] at hh
    linarith
  · intro hp
    change height p = -(1 / 2 : ℝ) at hp
    have hd : p ∈ radialCircleDomain := by
      change -1 < height p ∧ height p < 0
      rw [hp]
      norm_num
    refine ⟨⟨p, hd⟩, ?_, rfl⟩
    have hh := radialCircleProjection_height ⟨p, hd⟩
    change ‖(radialCircleProjection ⟨p, hd⟩).val.val‖ ^ 2 = (3 / 4 : ℝ)
    change height p = 1 - 2 * ‖(radialCircleProjection ⟨p, hd⟩).val.val‖ ^ 2 at hh
    rw [hp] at hh
    linarith

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

theorem radialPartitionedFace {f : Fin 4} (hf : radialFaces.faceKind f = .partitioned) :
    f = 3 := by
  fin_cases f <;> (first | rfl | cases hf)

theorem radialLoopFace_region : radialFaces.face (3 : Fin 4) ⊆ radialCircleRegion.region := by
  intro p hp
  have hh : height p = -(1 / 2 : ℝ) := hp
  rw [radialCircleRegion_range]
  exact ⟨by rw [hh]; norm_num, le_of_eq hh⟩

def radialLoopLayer : ArcLayer carrier radialEdgeLayer radialCircleRegion
    radialFaces radialHandleEnds radialRims where
  arcFaceCount := 0
  arcFace := fun j => Fin.elim0 j
  arcOwner := fun j => Fin.elim0 j
  arcOwner_kind := fun j => Fin.elim0 j
  arcBase := fun j => Fin.elim0 j
  arcBase_embedding := fun j => Fin.elim0 j
  arcFace_eq := fun j => Fin.elim0 j
  arcDefining := fun j => Fin.elim0 j
  arcBase_defining := fun j => Fin.elim0 j
  arcAnnulus := fun j => Fin.elim0 j
  arcAnnulus_continuous := fun j => Fin.elim0 j
  arcAnnulus_injective := fun j => Fin.elim0 j
  arcAnnulus_range := fun j => Fin.elim0 j
  arcAnnulus_proj := fun j => Fin.elim0 j
  loopFaceCount := 1
  loopFace := fun _ => radialFaces.face (3 : Fin 4)
  loopOwner := fun _ => (3 : Fin 4)
  loopOwner_kind := fun _ => rfl
  loopBase := fun _ => radialLoopBase
  loopBase_embedding := fun _ => radialLoopBase_embedding
  loopFace_eq := fun _ => radialLoopFace_eq.symm
  loopDefining := fun _ => (0 : Fin 2)
  loopBase_defining := fun _ => radialLoopBase_defining
  loopFace_closed := fun _ => isClosed_eq height_continuous continuous_const
  loopFace_nonempty := fun _ => ⟨radialLoopCarrier 1, radialLoopCarrier_height _⟩
  arcFace_disjoint := fun j => Fin.elim0 j
  loopFace_disjoint := fun j k hn => (hn (Subsingleton.elim j k)).elim
  arc_loop_disjoint := fun j => Fin.elim0 j
  face_partition f hf := by
    have he := radialPartitionedFace hf
    subst f
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((⟨h, _⟩ | ⟨j, _⟩) | ⟨j, _, hp⟩)
      · exact Fin.elim0 h
      · exact Fin.elim0 j
      · exact hp
    · intro hp
      exact Or.inr ⟨(0 : Fin 1), rfl, hp⟩
  face_region_inter f hf := by
    have he := radialPartitionedFace hf
    subst f
    ext p
    simp only [mem_inter_iff, mem_union, mem_iUnion]
    constructor
    · intro hp
      exact Or.inr ⟨(0 : Fin 1), rfl, hp.1⟩
    · rintro (⟨j, _⟩ | ⟨j, _, hp⟩)
      · exact Fin.elim0 j
      · exact ⟨hp, radialLoopFace_region hp⟩
  handleArc := fun h => Fin.elim0 h
  handleArc_owner := fun h => Fin.elim0 h
  handleArc_meets := fun h => Fin.elim0 h
  endDisk_loop_disjoint := fun h => Fin.elim0 h
  endDisk_rim := fun h => Fin.elim0 h
  arcEnd := fun j => Fin.elim0 j
  arcEnd_arc := fun j => Fin.elim0 j
  arcEnd_injective := fun j => Fin.elim0 j
  arcEnd_surjective := fun h => Fin.elim0 h
  arcAnnulus_end := fun j => Fin.elim0 j
  arcBase_end := fun j => Fin.elim0 j

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
