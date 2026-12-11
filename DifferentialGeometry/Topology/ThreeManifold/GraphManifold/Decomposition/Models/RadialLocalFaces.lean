module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialResidualFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialRimBase

@[expose] public section

section radialFibreFacesDonor

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
local instance radialFibreFacesCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialFibreFaces_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

def radialFibrePoint (b : radialCircleBase) : radialCircleDomain :=
  radialCircleProduct.symm (b, (1 : Circle))

theorem radialFibrePoint_projection (b : radialCircleBase) :
    radialCircleProjection (radialFibrePoint b) = b :=
  congrArg Prod.fst (radialCircleProduct.apply_symm_apply (b, (1 : Circle)))

theorem radialFibrePoint_mem (b : radialCircleBase) :
    (radialFibrePoint b).val ∈ radialCircleBundle.fibre b :=
  ⟨radialFibrePoint b, radialFibrePoint_projection b, rfl⟩

theorem radial_fibre_height (b : radialCircleBase) (p : carrier.Carrier)
    (hp : p ∈ radialCircleBundle.fibre b) : height p = 1 - 2 * ‖b.val.val‖ ^ 2 := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact (radialCircleProjection_height q).trans
    (congrArg (fun b' : radialCircleBase => 1 - 2 * ‖b'.val.val‖ ^ 2) hq)

theorem radial_fibre_level_iff {b : radialCircleBase} {t : ℝ} :
    radialCircleBundle.fibre b ⊆ {p | height p = t} ↔ 1 - 2 * ‖b.val.val‖ ^ 2 = t := by
  constructor
  · intro h
    have ht := h (radialFibrePoint_mem b)
    change height (radialFibrePoint b).val = t at ht
    exact (radial_fibre_height b _ (radialFibrePoint_mem b)).symm.trans ht
  · intro ht p hp
    change height p = t
    exact (radial_fibre_height b p hp).trans ht

theorem radial_fibre_horizontal_iff {b : radialCircleBase} {F : RadialTorusSlimCores.radialSlims.ResidualFace} :
    radialCircleBundle.fibre b ⊆ RadialTorusSlimCores.radialSlims.residualSet F ↔
      ‖b.val.val‖ ^ 2 = (3 / 4 : ℝ) := by
  rw [radial_residual_height, radial_fibre_level_iff]
  constructor <;> intro h <;> linarith only [h]

theorem radial_wholeVertical_height (C : RadialEdgeBundle.radialEdgeBundle.EdgeBaseComponent) :
    RadialEdgeBundle.radialEdgeBundle.wholeVertical C = {p | height p = -(3 / 4 : ℝ)} := by
  unfold EdgeBundle.wholeVertical
  rw [radialBaseComponent_univ]
  exact radial_vertical_height

theorem radial_fibre_vertical_iff {b : radialCircleBase}
    {C : RadialEdgeBundle.radialEdgeBundle.EdgeBaseComponent} :
    radialCircleBundle.fibre b ⊆ RadialEdgeBundle.radialEdgeBundle.wholeVertical C ↔
      ‖b.val.val‖ ^ 2 = (7 / 8 : ℝ) := by
  rw [radial_wholeVertical_height, radial_fibre_level_iff]
  constructor <;> intro h <;> linarith only [h]

theorem radial_newEnd_unique (e : RadialTorusSlimCores.radialSlims.NewEnd) : e = radialNewEnd := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact @Subsingleton.elim (Fin 1) inferInstance _ _
  · exact RadialTorusSlimCores.radialSlim_new_true e

theorem radial_residual_unique (F : RadialTorusSlimCores.radialSlims.ResidualFace) : F = radialResidualFace := by
  cases F with
  | inl F =>
    have hf := radial_neighbour_unique F.val
    have hn := F.property radialSharedEnd
    rw [hf] at hn
    exact (hn rfl).elim
  | inr e => exact congrArg Sum.inr (radial_newEnd_unique e)

theorem radial_component_unique (C : RadialEdgeBundle.radialEdgeBundle.EdgeBaseComponent) :
    C = radialBaseComponent := by
  apply Subtype.ext
  rw [radialBaseComponent_univ, radialBaseComponent_univ]

def radialFaceEquiv : Fin 2 ≃ CircleFaceLabel RadialTorusSlimCores.radialSlims.ResidualFace
    RadialEdgeBundle.radialEdgeBundle.EdgeBaseComponent where
  toFun l := if l = 0 then .horizontal radialResidualFace else .vertical radialBaseComponent
  invFun f := match f with
    | .horizontal _ => 0
    | .vertical _ => 1
  left_inv := by
    intro l
    fin_cases l <;> rfl
  right_inv := by
    intro f
    cases f with
    | horizontal F =>
      have hf := radial_residual_unique F
      subst F
      rfl
    | vertical C =>
      have hc := radial_component_unique C
      subst C
      rfl

theorem radial_fibre_face_iff {l : Fin 2} {b : radialCircleBase} :
    radialCircleBundle.fibre b ⊆ circleFaceSet RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle
      (radialFaceEquiv l) ↔ radialCircleDefining l b = 0 := by
  fin_cases l
  · change radialCircleBundle.fibre b ⊆ RadialTorusSlimCores.radialSlims.residualSet radialResidualFace ↔
      (3 / 4 : ℝ) - ‖b.val.val‖ ^ 2 = 0
    rw [radial_fibre_horizontal_iff]
    constructor <;> intro h <;> linarith only [h]
  · change radialCircleBundle.fibre b ⊆ RadialEdgeBundle.radialEdgeBundle.wholeVertical radialBaseComponent ↔
      ‖b.val.val‖ ^ 2 - (7 / 8 : ℝ) = 0
    rw [radial_fibre_vertical_iff]
    constructor <;> intro h <;> linarith only [h]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
end
end radialFibreFacesDonor

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

theorem radial_cbase_iff {b : radialCircleBase} : b ∈ radialCircleBundle.cbase ↔
    ∀ l : Fin 2, radialCircleDefining l b ≤ 0 := by
  change b ∈ radialCircleCornerBase ↔ _
  rw [radialCircleCornerBase_eq]
  rfl

theorem radial_frontier_active (b : radialCircleBase)
    (hb : b ∈ frontier radialCircleBundle.cbase) :
    ∃ l : Fin 2, radialCircleDefining l b = 0 := by
  have hm : b ∈ radialCircleBundle.cbase := by
    change b ∈ radialCircleCornerBase
    have hcl : IsClosed radialCircleCornerBase :=
      (isClosed_le continuous_const radialBaseNorm_smooth.continuous).inter
        (isClosed_le radialBaseNorm_smooth.continuous continuous_const)
    exact hcl.frontier_subset hb
  have hle := radial_cbase_iff.mp hm
  by_contra hz
  have hs0 : radialCircleDefining (0 : Fin 2) b < 0 :=
    lt_of_le_of_ne (hle 0) fun h => hz ⟨0, h⟩
  have hs1 : radialCircleDefining (1 : Fin 2) b < 0 :=
    lt_of_le_of_ne (hle 1) fun h => hz ⟨1, h⟩
  have ho : IsOpen {c : radialCircleBase | radialCircleDefining 0 c < 0 ∧
      radialCircleDefining 1 c < 0} :=
    (isOpen_lt (radialCircleDefining_smooth 0).continuous continuous_const).inter
      (isOpen_lt (radialCircleDefining_smooth 1).continuous continuous_const)
  have hsub : {c : radialCircleBase | radialCircleDefining 0 c < 0 ∧
      radialCircleDefining 1 c < 0} ⊆ radialCircleBundle.cbase := by
    intro c hc
    exact radial_cbase_iff.mpr (Fin.forall_fin_two.mpr ⟨hc.1.le, hc.2.le⟩)
  exact hb.2 (interior_maximal hsub ho ⟨hs0, hs1⟩)

def radialOtherFace (l : Fin 2) : Fin 2 := if l = 0 then 1 else 0

theorem radialOtherFace_ne (l : Fin 2) : radialOtherFace l ≠ l := by
  fin_cases l <;> decide

def radialFaceNeighbourhood (l : Fin 2) : TopologicalSpace.Opens radialCircleBase :=
  ⟨{b | radialCircleDefining (radialOtherFace l) b < 0},
    isOpen_lt (radialCircleDefining_smooth _).continuous continuous_const⟩

theorem radial_active_neighbourhood (b : radialCircleBase) (l : Fin 2)
    (hb : b ∈ radialCircleBundle.cbase) (hl : radialCircleDefining l b = 0) :
    b ∈ radialFaceNeighbourhood l := by
  exact lt_of_le_of_ne (radial_cbase_iff.mp hb (radialOtherFace l))
    fun h => radialCircleDefining_no_double b (radialOtherFace_ne l) h hl

theorem radial_local_cbase (l : Fin 2) :
    radialCircleBundle.cbase ∩ (radialFaceNeighbourhood l : Set radialCircleBase) =
      {b | b ∈ radialFaceNeighbourhood l ∧ radialCircleDefining l b ≤ 0} := by
  ext b
  constructor
  · intro hb
    exact ⟨hb.2, radial_cbase_iff.mp hb.1 l⟩
  · rintro ⟨hn, hl⟩
    refine ⟨radial_cbase_iff.mpr (Fin.forall_fin_two.mpr ?_), hn⟩
    fin_cases l
    · exact ⟨hl, by simpa [radialOtherFace] using hn.le⟩
    · exact ⟨by simpa [radialOtherFace] using hn.le, hl⟩

theorem radial_defining_onto (l : Fin 2) (b : radialCircleBase) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (radialCircleDefining l) b) := by
  let d : TangentSpace (𝓡 2) b →L[ℝ] ℝ :=
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (radialCircleDefining l) b
  change Surjective d
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp (radialCircleDefining_regular l b)
  have hn : d v ≠ 0 := hv
  intro r
  refine ⟨(r / d v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]

theorem radial_local_faces : ∀ c ∈ frontier radialCircleBundle.cbase,
    ∃ U : TopologicalSpace.Opens radialCircleBase, c ∈ U ∧
      ∃ (L : Finset (CircleFaceLabel RadialTorusSlimCores.radialSlims.ResidualFace
          RadialEdgeBundle.radialEdgeBundle.EdgeBaseComponent))
        (φ : CircleFaceLabel RadialTorusSlimCores.radialSlims.ResidualFace RadialEdgeBundle.radialEdgeBundle.EdgeBaseComponent →
          radialCircleBase → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ radialCircleBundle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ radialCircleBundle.cbase ∧
              radialCircleBundle.fibre c' ⊆ circleFaceSet RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        radialCircleBundle.cbase ∩ (U : Set radialCircleBase) =
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  classical
  intro c hc
  obtain ⟨l, hl⟩ := radial_frontier_active c hc
  have hm : c ∈ radialCircleBundle.cbase := by
    change c ∈ radialCircleCornerBase
    have hcl : IsClosed radialCircleCornerBase :=
      (isClosed_le continuous_const radialBaseNorm_smooth.continuous).inter
        (isClosed_le radialBaseNorm_smooth.continuous continuous_const)
    exact hcl.frontier_subset hc
  let L : Finset (CircleFaceLabel RadialTorusSlimCores.radialSlims.ResidualFace
      RadialEdgeBundle.radialEdgeBundle.EdgeBaseComponent) := {radialFaceEquiv l}
  let φ : CircleFaceLabel RadialTorusSlimCores.radialSlims.ResidualFace RadialEdgeBundle.radialEdgeBundle.EdgeBaseComponent →
      radialCircleBase → ℝ := fun f => radialCircleDefining (radialFaceEquiv.symm f)
  have hφ : φ (radialFaceEquiv l) = radialCircleDefining l := by
    change radialCircleDefining (radialFaceEquiv.symm (radialFaceEquiv l)) = _
    rw [radialFaceEquiv.symm_apply_apply]
  refine ⟨radialFaceNeighbourhood l, radial_active_neighbourhood c l hm hl,
    L, φ, ?_, ?_, ?_, ?_, ?_⟩
  · simp [L]
  · simp [L]
  · intro f hf
    rw [Finset.mem_singleton.mp hf, hφ]
    refine ⟨(radialCircleDefining_smooth l).contMDiffOn, hl, ?_⟩
    ext b
    simp only [mem_ofPred_eq]
    rw [radial_fibre_face_iff]
  · intro g
    let k : L := ⟨radialFaceEquiv l, Finset.mem_singleton_self _⟩
    obtain ⟨w, hw⟩ := radial_defining_onto l c (g k)
    refine ⟨w, funext fun f => ?_⟩
    rw [show f = k from Subtype.ext (Finset.mem_singleton.mp f.property)]
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ (radialFaceEquiv l)) c w = g k
    rw [hφ]
    exact hw
  · rw [radial_local_cbase]
    ext b
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hn, hb⟩
      refine ⟨hn, ?_⟩
      intro f hf
      rw [Finset.mem_singleton.mp hf, hφ]
      exact hb
    · rintro ⟨hn, hb⟩
      refine ⟨hn, ?_⟩
      have h := hb (radialFaceEquiv l) (Finset.mem_singleton_self _)
      rwa [hφ] at h

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
