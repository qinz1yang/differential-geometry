module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerPatch
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialLocalFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialStageRows
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

local instance radialStageGeometryCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance radialStageGeometry_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem radialCut_edgeEnd_isEmpty : IsEmpty radialCutRows.edge.EdgeEnd :=
  ⟨fun e => by
    have h : e.1 ∈ frontier (Subtype.val ⁻¹' (univ : Set Circle) :
        Set (⊤ : TopologicalSpace.Opens Circle)) := e.2
    rw [preimage_univ, frontier_univ] at h
    exact h⟩

theorem radialCut_coverFacts : CutCoverFacts radialStage radialCut where
  cover := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ interior ((⋃ i, range (RadialTorusSlimCores.radialZeros.piece i).map) ∪
        ⋃ b, range (RadialTorusCores.radialCuspCores.piece b).map)
    · exact Or.inl (Or.inl (interior_subset hx))
    · by_cases h2 : x ∈ Topology.relInterior (zeroCuspComplement RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores) radialCut.slimSet
      · exact Or.inl (Or.inr ((relInterior_subset _ _ h2).2))
      · exact Or.inr ⟨hx, h2⟩
  slimSet_subset_M₁ := by
    intro x hx
    rw [radialCut_slimSet, radial_slim_union, RadialTorusSlim.slimToCarrier_range] at hx
    change x ∈ zeroCuspComplement RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores
    rw [radial_first_remainder]
    exact hx.2
  edgeSet_subset_M₂ := by
    intro x hx
    rw [radialCut_edgeSet, radial_edge_height] at hx
    rw [radialCut_slimRegion_eq, radialSlimRegion_eq_height_le]
    change height x ≤ -(1 / 2 : ℝ)
    have h : height x ≤ -(3 / 4 : ℝ) := hx
    linarith
  zero_cusp_disjoint i _ := Fin.elim0 i

attribute [instance] radialCut_edgeEnd_isEmpty

theorem radialCut_horizontalDisks : radialCutRows.edge.horizontalDisks = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨e, -⟩ := mem_iUnion.1 hx
    exact isEmptyElim e

def radialCutFaces : JunctionFaceFacts radialStage radialCut radialCutRows where
  horizontal e := isEmptyElim e
  horizontal_disk e := isEmptyElim e
  edge_faces F := by
    have h1 : radialCut.edgeSet ∩ radialCutRows.slimPieces.residualSet F = ∅ := by
      rw [radialCut_edgeSet]
      exact radial_edge_residual_disjoint F
    rw [h1]
    symm
    exact eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨e, -⟩ := mem_iUnion.1 hx
      exact isEmptyElim e
  frontier_M₂_eq_residualBoundary := by
    rw [radialCut_slimRegion_eq]
    exact radial_frontier_boundary
  region_boundary := by
    rw [radialCut_horizontalDisks, radialCut_thirdRegion_eq_circleRegion]
    have h := radial_region_boundary
    rw [radial_horizontal_empty] at h
    exact h
  slimSet_inter_M₂_eq_iUnion_endSet := by
    rw [radialCut_slimSet, radialCut_slimRegion_eq]
    exact radial_slim
  shared_removed σ := by
    rw [radialCut_slimSet]
    exact radial_shared_removed σ

def circleLabelEquiv {Hor V V' : Type*} (e : V ≃ V') : CircleFaceLabel Hor V ≃
    CircleFaceLabel Hor V' where
  toFun f := match f with
    | .horizontal F => .horizontal F
    | .vertical c => .vertical (e c)
  invFun f := match f with
    | .horizontal F => .horizontal F
    | .vertical c => .vertical (e.symm c)
  left_inv f := by cases f <;> simp
  right_inv f := by cases f <;> simp

def radialCutFaceEquiv : Fin 2 ≃ CircleFaceLabel RadialTorusSlimCores.radialSlims.ResidualFace
    radialCutRows.edge.EdgeBaseComponent :=
  radialFaceEquiv.trans (circleLabelEquiv (baseComponentEquiv RadialEdgeBundle.radialEdgeBundle.cbase))

theorem radialCut_rim (c : radialCutRows.edge.Base) :
    radialCutRows.edge.rim c = RadialEdgeBundle.radialEdgeBundle.rim c.1 :=
  rim_ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _) c

theorem radialCut_circleFibre (c : radialCutRows.circle.Base) :
    radialCutRows.circle.fibre c = radialCircleBundle.fibre c.1 :=
  fibre_ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)
    (radialCut_thirdRegion_eq_circleRegion.trans radialCut_circleRegion.symm) c

theorem radialCut_vertical :
    radialCutRows.edge.vertical = RadialEdgeBundle.radialEdgeBundle.vertical :=
  vertical_ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _)

theorem radialCut_wholeVertical (C' : Component RadialEdgeBundle.radialEdgeBundle.cbase) :
    radialCutRows.edge.wholeVertical (baseComponentEquiv RadialEdgeBundle.radialEdgeBundle.cbase C') =
      RadialEdgeBundle.radialEdgeBundle.wholeVertical C' :=
  wholeVertical_ofBundles RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores radialSlimStage RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle ⟨(1 : Circle), mem_univ _⟩ radialSlimInterval radialSlimInterval radialSlimInterval_compact
    radialSlimInterval_compact (inter_univ _).symm radialSlimStage_slabImage_union_facePoints_subset_interior (disjoint_empty _) C'

theorem radialCut_faceSet (l : Fin 2) :
    circleFaceSet radialCutRows.slimPieces radialCutRows.edge (radialCutFaceEquiv l) =
      circleFaceSet RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle (radialFaceEquiv l) := by
  fin_cases l
  · rfl
  · exact radialCut_wholeVertical radialBaseComponent

theorem radialCut_localFaces : ∀ c ∈ frontier radialCutRows.circle.cbase,
    ∃ U : TopologicalSpace.Opens radialCutRows.circle.Base, c ∈ U ∧
      ∃ (L : Finset (CircleFaceLabel radialCutRows.slimPieces.ResidualFace
          radialCutRows.edge.EdgeBaseComponent))
        (φ : CircleFaceLabel radialCutRows.slimPieces.ResidualFace
          radialCutRows.edge.EdgeBaseComponent → radialCutRows.circle.Base → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ radialCutRows.circle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ radialCutRows.circle.cbase ∧
              radialCutRows.circle.fibre c' ⊆
                circleFaceSet radialCutRows.slimPieces radialCutRows.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        radialCutRows.circle.cbase ∩ (U : Set radialCutRows.circle.Base) =
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  classical
  intro c hc
  have hopen : IsOpenMap (Subtype.val : (⊤ : TopologicalSpace.Opens radialCircleBase) →
      radialCircleBase) :=
    (⊤ : TopologicalSpace.Opens radialCircleBase).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have hfr : c.1 ∈ frontier radialCircleBundle.cbase := by
    have h := hopen.preimage_frontier_eq_frontier_preimage continuous_subtype_val
      radialCircleBundle.cbase
    exact (h ▸ hc : c ∈ Subtype.val ⁻¹' frontier radialCircleBundle.cbase)
  obtain ⟨l, hl⟩ := radial_frontier_active c.1 hfr
  have hm : c.1 ∈ radialCircleBundle.cbase :=
    radialCircleCornerBase_compact.isClosed.frontier_subset hfr
  let φ : CircleFaceLabel radialCutRows.slimPieces.ResidualFace
      radialCutRows.edge.EdgeBaseComponent → radialCutRows.circle.Base → ℝ :=
    fun f b => radialCircleDefining (radialCutFaceEquiv.symm f) b.1
  have hφ : φ (radialCutFaceEquiv l) = fun b => radialCircleDefining l b.1 := by
    funext b
    change radialCircleDefining (radialCutFaceEquiv.symm (radialCutFaceEquiv l)) b.1 = _
    rw [radialCutFaceEquiv.symm_apply_apply]
  refine ⟨⟨Subtype.val ⁻¹' (radialFaceNeighbourhood l : Set radialCircleBase),
    (radialFaceNeighbourhood l).isOpen.preimage continuous_subtype_val⟩,
    radial_active_neighbourhood c.1 l hm hl, {radialCutFaceEquiv l}, φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_eq (Finset.card_singleton _).symm
  · exact (Finset.card_singleton _).le.trans (by norm_num)
  · intro f hf
    have he : f = radialCutFaceEquiv l := Finset.mem_singleton.mp hf
    subst f
    rw [hφ]
    refine ⟨((radialCircleDefining_smooth l).comp contMDiff_subtype_val).contMDiffOn, hl, ?_⟩
    ext b
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hU, hcb, hz⟩
      refine ⟨hU, hcb, ?_⟩
      rw [radialCut_circleFibre, radialCut_faceSet]
      exact radial_fibre_face_iff.mpr hz
    · rintro ⟨hU, hcb, hsub⟩
      refine ⟨hU, hcb, ?_⟩
      rw [radialCut_circleFibre, radialCut_faceSet] at hsub
      exact radial_fibre_face_iff.mp hsub
  · intro g
    let k : ({radialCutFaceEquiv l} : Finset (CircleFaceLabel radialCutRows.slimPieces.ResidualFace
        radialCutRows.edge.EdgeBaseComponent)) := ⟨radialCutFaceEquiv l, Finset.mem_singleton_self _⟩
    obtain ⟨w, hw⟩ := radial_defining_onto l c.1 (g k)
    refine ⟨w, ?_⟩
    funext f
    have he : f = k := Subtype.ext (Finset.mem_singleton.mp f.property)
    rw [he]
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ (radialCutFaceEquiv l)) c w = g k
    have h := DifferentialGeometry.mfderiv_restrict_open (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
      (radialCircleDefining l) (⊤ : TopologicalSpace.Opens radialCircleBase) c
    rw [hφ]
    exact (congrArg (fun L => L w) h).trans hw
  · ext b
    have h := Set.ext_iff.1 (radial_local_cbase l) b.1
    simp only [mem_ofPred_eq, mem_inter_iff] at h ⊢
    constructor
    · rintro ⟨hb, hn⟩
      refine ⟨hn, fun f hf => ?_⟩
      have he : f = radialCutFaceEquiv l := Finset.mem_singleton.mp hf
      rw [he]
      have hle := (h.1 ⟨hb, hn⟩).2
      change radialCircleDefining (radialCutFaceEquiv.symm (radialCutFaceEquiv l)) b.1 ≤ 0
      rw [radialCutFaceEquiv.symm_apply_apply]
      exact hle
    · rintro ⟨hn, hle⟩
      have hle' := hle (radialCutFaceEquiv l) (Finset.mem_singleton_self _)
      change radialCircleDefining (radialCutFaceEquiv.symm (radialCutFaceEquiv l)) b.1 ≤ 0 at hle'
      rw [radialCutFaceEquiv.symm_apply_apply] at hle'
      exact ⟨(h.2 ⟨hn, hle'⟩).1, hn⟩

def radialCutRims : JunctionRimFacts radialStage radialCut radialCutRows where
  rimBase c := ⟨radialRimBase c.1, TopologicalSpace.Opens.mem_top _⟩
  rimBase_smooth :=
    ((DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff
      (⊤ : TopologicalSpace.Opens radialCircleBase) _).mp
        (radialRimBase_smooth.comp contMDiff_subtype_val)).contMDiffOn
  rim_fibre c _ := (radialCut_rim c).trans ((radial_rim_fibre c.1).trans
    (radialCut_circleFibre ⟨radialRimBase c.1, TopologicalSpace.Opens.mem_top _⟩).symm)
  edge_region := by
    rw [radialCut_edgeSet, radialCut_thirdRegion_eq_circleRegion, radialCut_vertical]
    exact radial_edge_region
  local_faces := radialCut_localFaces

def radialCutCorners : CornerCutFacts radialCutFaces radialCutRims where
  descent e := isEmptyElim e
  rank e := isEmptyElim e
  descended e := isEmptyElim e

def radialCutGeometry : CutGeometry radialStage radialCut where
  rows := radialCutRows
  cover := radialCut_coverFacts
  faces := radialCutFaces
  rims := radialCutRims
  corners := radialCutCorners

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
