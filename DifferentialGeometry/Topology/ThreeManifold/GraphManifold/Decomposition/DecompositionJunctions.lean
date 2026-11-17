module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem relInt_subset_right {X : Type*} [TopologicalSpace X] {A S : Set X} : Topology.relInterior A S ⊆ S := by
  rintro _ ⟨x, hx, rfl⟩
  exact interior_subset (s := Subtype.val ⁻¹' S) hx

theorem interior_subset_relInt {X : Type*} [TopologicalSpace X] {A S : Set X}
    (h : S ⊆ A) : interior S ⊆ Topology.relInterior A S := by
  intro x hx
  refine ⟨⟨x, h (interior_subset hx)⟩, ?_, rfl⟩
  exact mem_interior.2 ⟨Subtype.val ⁻¹' interior S,
    fun y (hy : (y : X) ∈ interior S) => interior_subset (s := S) hy,
    isOpen_interior.preimage continuous_subtype_val, hx⟩

namespace SlimCutPieces

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} (S : SlimCutPieces A D)

theorem union_eq : S.pieces.union = D.slimSet := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨h, hmem⟩ := (S.piece_range j ▸ hj : x ∈ _)
    exact ⟨h, (S.componentEquiv j).subset hmem⟩
  · rintro ⟨h, hd⟩
    refine mem_iUnion.2 ⟨S.componentEquiv.symm (Component.of hd), ?_⟩
    rw [S.piece_range]
    refine ⟨h, ?_⟩
    rw [S.componentEquiv.apply_symm_apply]
    exact mem_connectedComponentIn hd

end SlimCutPieces

namespace CutRows

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} (R : CutRows A D)

theorem edgePiece_eq : R.edge.edgePiece = D.edgeSet :=
  D.edgePiece_edgeBundleOfCut R.edgeFacts

theorem slimExcisedRegion_eq : slimExcisedRegion R.slimPieces = D.M₂ := by
  change zeroCuspComplement A.zero A.cusp \ Topology.relInterior (zeroCuspComplement A.zero A.cusp) R.slimPieces.union = _
  rw [R.slim.union_eq]
  rfl

theorem edgeExcisedRegion_eq : edgeExcisedRegion R.slimPieces R.edge = D.M₃ := by
  change slimExcisedRegion R.slimPieces \ Topology.relInterior (slimExcisedRegion R.slimPieces) R.edge.edgePiece = _
  rw [R.slimExcisedRegion_eq, R.edgePiece_eq]
  rfl

end CutRows

section Pieces

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} (H : CutGeometry A D)

theorem slimRange_subset_slimSet (j : Fin H.rows.slimPieces.count) :
    range (H.rows.slimPieces.piece j).map ⊆ D.slimSet := by
  rw [← H.rows.slim.union_eq]
  exact subset_iUnion (fun j => range (H.rows.slimPieces.piece j).map) j

theorem edgePiece_subset_M₂ : H.rows.edge.edgePiece ⊆ D.M₂ := by
  rw [H.rows.edgePiece_eq]
  exact H.cover.edgeSet_subset_M₂

theorem region_eq_M₃ : H.rows.circle.region = D.M₃ :=
  D.region_circleBundleOfCut_eq_M₃ H.rows.circleFacts

theorem region_subset_M₂ : H.rows.circle.region ⊆ D.M₂ := by
  rw [region_eq_M₃ H]
  exact D.M₃_subset_M₂

theorem disjoint_zero_interior (i : Fin A.zero.count) {Y : Set W.Carrier}
    (hY : Y ⊆ zeroCuspComplement A.zero A.cusp) : Disjoint (interior (range (A.zero.piece i).map)) Y := by
  refine Set.disjoint_left.2 fun x hx hxY => ?_
  refine hY hxY (interior_mono ?_ hx)
  exact (subset_iUnion (fun i => range (A.zero.piece i).map) i).trans subset_union_left

theorem disjoint_cusp_interior (b : Fin n) {Y : Set W.Carrier}
    (hY : Y ⊆ zeroCuspComplement A.zero A.cusp) : Disjoint (interior (range (A.cusp.piece b).map)) Y := by
  refine Set.disjoint_left.2 fun x hx hxY => ?_
  refine hY hxY (interior_mono ?_ hx)
  exact (subset_iUnion (fun b => range (A.cusp.piece b).map) b).trans subset_union_right

theorem disjoint_slim_interior (j : Fin H.rows.slimPieces.count) {Y : Set W.Carrier}
    (hY : Y ⊆ D.M₂) : Disjoint (interior (range (H.rows.slimPieces.piece j).map)) Y := by
  refine Set.disjoint_left.2 fun x hx hxY => (hY hxY).2 ?_
  exact interior_subset_relInt H.cover.slimSet_subset_M₁
    (interior_mono (slimRange_subset_slimSet H j) hx)

theorem disjoint_edge_interior {Y : Set W.Carrier} (hY : Y ⊆ D.M₃) :
    Disjoint (interior H.rows.edge.edgePiece) Y := by
  refine Set.disjoint_left.2 fun x hx hxY => (hY hxY).2 ?_
  rw [H.rows.edgePiece_eq] at hx
  exact interior_subset_relInt H.cover.edgeSet_subset_M₂ hx

end Pieces

section Junctions

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} (H : CutGeometry A D)

theorem cover : (⋃ a, allPieces H.rows.slimPieces H.rows.edge H.rows.circle a) = univ := by
  refine eq_univ_of_univ_subset fun x _ => ?_
  have hx : x ∈ (((⋃ i, range (A.zero.piece i).map) ∪ ⋃ b, range (A.cusp.piece b).map) ∪
      D.slimSet) ∪ D.M₂ := by
    rw [H.cover.cover]
    trivial
  rcases hx with ((hz | hc) | hs) | hm
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨Sum.inl (Sum.inl i), hi⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨Sum.inl (Sum.inr (Sum.inl b)), hb⟩
  · rw [← H.rows.slim.union_eq] at hs
    obtain ⟨j, hj⟩ := mem_iUnion.1 hs
    exact mem_iUnion.2 ⟨Sum.inl (Sum.inr (Sum.inr j)), hj⟩
  · by_cases hrel : x ∈ Topology.relInterior D.M₂ D.edgeSet
    · refine mem_iUnion.2 ⟨Sum.inr true, ?_⟩
      change x ∈ H.rows.edge.edgePiece
      rw [H.rows.edgePiece_eq]
      exact relInt_subset_right hrel
    · refine mem_iUnion.2 ⟨Sum.inr false, ?_⟩
      change x ∈ H.rows.circle.region
      rw [region_eq_M₃ H]
      exact ⟨hm, hrel⟩

theorem interiors_disjoint : Pairwise fun a a' =>
    Disjoint (interior (allPieces H.rows.slimPieces H.rows.edge H.rows.circle a))
      (interior (allPieces H.rows.slimPieces H.rows.edge H.rows.circle a')) := by
  have hSlM1 : ∀ j, range (H.rows.slimPieces.piece j).map ⊆ zeroCuspComplement A.zero A.cusp :=
    fun j => (slimRange_subset_slimSet H j).trans H.cover.slimSet_subset_M₁
  have hEdM2 := edgePiece_subset_M₂ H
  have hReM2 := region_subset_M₂ H
  have hM2M1 : D.M₂ ⊆ zeroCuspComplement A.zero A.cusp := D.M₂_subset_M₁
  have hReM3 : H.rows.circle.region ⊆ D.M₃ := (region_eq_M₃ H).subset
  intro a a' hne
  rcases a with ((i | b | j) | c) <;> rcases a' with ((i' | b' | j') | c')
  · exact (A.zero.disjoint (fun h => hne (congrArg (fun k => Sum.inl (Sum.inl k)) h))).mono
      interior_subset interior_subset
  · exact (H.cover.zero_cusp_disjoint i b').mono interior_subset interior_subset
  · exact (disjoint_zero_interior i (hSlM1 j')).mono_right interior_subset
  · rcases c' with _ | _
    · exact (disjoint_zero_interior i (hReM2.trans hM2M1)).mono_right interior_subset
    · exact (disjoint_zero_interior i (hEdM2.trans hM2M1)).mono_right interior_subset
  · exact ((H.cover.zero_cusp_disjoint i' b).mono interior_subset interior_subset).symm
  · exact (A.cusp.disjoint (fun h => hne (congrArg (fun k => Sum.inl (Sum.inr (Sum.inl k)))
      h))).mono interior_subset interior_subset
  · exact (disjoint_cusp_interior b (hSlM1 j')).mono_right interior_subset
  · rcases c' with _ | _
    · exact (disjoint_cusp_interior b (hReM2.trans hM2M1)).mono_right interior_subset
    · exact (disjoint_cusp_interior b (hEdM2.trans hM2M1)).mono_right interior_subset
  · exact ((disjoint_zero_interior i' (hSlM1 j)).mono_right interior_subset).symm
  · exact ((disjoint_cusp_interior b' (hSlM1 j)).mono_right interior_subset).symm
  · exact (H.rows.slimPieces.disjoint (fun h => hne (congrArg (fun k =>
      Sum.inl (Sum.inr (Sum.inr k))) h))).mono interior_subset interior_subset
  · rcases c' with _ | _
    · exact (disjoint_slim_interior H j hReM2).mono_right interior_subset
    · exact (disjoint_slim_interior H j hEdM2).mono_right interior_subset
  · rcases c with _ | _
    · exact ((disjoint_zero_interior i' (hReM2.trans hM2M1)).mono_right
        interior_subset).symm
    · exact ((disjoint_zero_interior i' (hEdM2.trans hM2M1)).mono_right
        interior_subset).symm
  · rcases c with _ | _
    · exact ((disjoint_cusp_interior b' (hReM2.trans hM2M1)).mono_right
        interior_subset).symm
    · exact ((disjoint_cusp_interior b' (hEdM2.trans hM2M1)).mono_right
        interior_subset).symm
  · rcases c with _ | _
    · exact ((disjoint_slim_interior H j' hReM2).mono_right interior_subset).symm
    · exact ((disjoint_slim_interior H j' hEdM2).mono_right interior_subset).symm
  · rcases c with _ | _ <;> rcases c' with _ | _
    · exact (hne rfl).elim
    · exact ((disjoint_edge_interior H hReM3).mono_right interior_subset).symm
    · exact (disjoint_edge_interior H hReM3).mono_right interior_subset
    · exact (hne rfl).elim

def junctions_of_decomposition74 (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (H : CutGeometry A D) :
    Junctions W E A.zero A.cusp H.rows.slimPieces H.rows.edge H.rows.circle where
  cover := cover H
  interiors_disjoint := interiors_disjoint H
  shared_eq := H.rows.slim.shared_eq
  zero_cusp_disjoint := H.cover.zero_cusp_disjoint
  horizontal := H.faces.horizontal
  horizontal_disk := H.faces.horizontal_disk
  edge_faces := fun F => by
    rw [H.rows.edgePiece_eq]
    exact H.faces.edge_faces F
  rimBase := H.rims.rimBase
  rimBase_smooth := H.rims.rimBase_smooth
  rim_fibre := H.rims.rim_fibre
  edge_region := by
    rw [H.rows.edgePiece_eq, region_eq_M₃ H]
    exact H.rims.edge_region
  local_faces := H.rims.local_faces
  region_eq := by
    rw [H.rows.edgeExcisedRegion_eq, region_eq_M₃ H]
  frontier_slimExcisedRegion_eq_residualBoundary := by
    rw [H.rows.slimExcisedRegion_eq]
    exact H.faces.frontier_M2
  region_boundary := by
    rw [region_eq_M₃ H]
    exact H.faces.region_boundary
  slim_union_inter_slimExcisedRegion_eq_iUnion_endSet := by
    rw [H.rows.slim.union_eq, H.rows.slimExcisedRegion_eq]
    exact H.faces.slim_M2
  shared_removed := fun σ => by
    rw [H.rows.slim.union_eq]
    exact H.faces.shared_removed σ

end Junctions

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
