module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimQuadrant
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Adapted
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FixSeamRemoval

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

theorem CircleBundle.isOpen_tube (R : CircleBundle W) {B : Set R.Base} (hB : IsOpen B) :
    IsOpen (R.tube B) :=
  R.domain.isOpen.isOpenMap_subtype_val _ (hB.preimage R.proj.continuous)

theorem EdgeBundle.isClosed_edgePiece (P : EdgeBundle W) : IsClosed P.edgePiece :=
  (P.proper P.cbase P.cbase_compact).isClosed

theorem EdgeBundle.wholeComponent_subset_edgePiece (P : EdgeBundle W) (C : P.EdgeBaseComponent) :
    P.wholeComponent C ⊆ P.edgePiece := by
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  exact ⟨x, ⟨Component.subset _ hx, hx'⟩, rfl⟩

theorem SlimPieces.isClosed_rowSet {Z : ZeroDomains W} {C : CuspCores W E}
    (S : SlimPieces W Z C) (a : S.RowIndex) : IsClosed (S.rowSet a) := by
  rcases a with i | b | j
  · exact (Z.piece i).isClosed_range
  · exact (C.piece b).isClosed_range
  · exact (S.piece j).isClosed_range

theorem LabelledCornerCompatibility.handleEnd_index_eq {Pr : Prepared W E} {H : EdgeLayer W}
    {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibility Pr H circ K) {V : VertexLayer W}
    (vlink : VertexModelLink Pr.rows V) {circ' : CircleRegion W} {S : SeamLayer W V circ'}
    {O : PortLayer W E V} {F : FaceLayer W E V S O} (HE : HandleEndLayer W V H F)
    (h : Fin H.handleCount) (b : Bool) :
    vlink.index (HE.handleEnd h b) = L.handleEndOwner h b := by
  classical
  set e := L.edgeLink.endOfHandle h b with he
  set T := Pr.rows.labelledTubes with hT
  set R := Pr.rows.circle with hR
  have hp : ((1 : Circle), ((0 : ℝ), (0 : ℝ))) ∈ (K.rimChart h b).source :=
    (K.rim_source h b).2 (by simp [rimBox])
  have hyT : K.rimChart h b ((1 : Circle), ((0 : ℝ), (0 : ℝ))) ∈ T.tube e :=
    L.target_in_raw_tube h b ((K.rimChart h b).map_source hp)
  have hyD : K.rimChart h b ((1 : Circle), ((0 : ℝ), (0 : ℝ))) ∈ (H.handle h).endDisk b := by
    have hmem : K.rimChart h b ((1 : Circle), ((0 : ℝ), (0 : ℝ))) ∈
        K.rimChart h b '' {p | p.2 = (0, 0)} := ⟨_, rfl, rfl⟩
    rw [K.rim_label h b] at hmem
    obtain ⟨w, -, hw⟩ := hmem
    exact ⟨w, hw⟩
  have hyB : K.rimChart h b ((1 : Circle), ((0 : ℝ), (0 : ℝ))) ∈
      (V.vertex (HE.handleEnd h b)).boundaryImage := by
    rw [← F.face_exhausted]
    exact mem_iUnion₂.2 ⟨HE.handleFace h b, HE.handleFace_owner h b, HE.handleEnd_face h b hyD⟩
  obtain ⟨m, -, hm⟩ := hyB
  have hTopen : IsOpen (T.tube e) := R.isOpen_tube (T.base e).isOpen
  obtain ⟨z, hzT, hzI⟩ := exists_mem_inter_interior_range (finrank_euclideanSpace_fin)
    (V.vertex (HE.handleEnd h b)).piece.smooth (V.vertex (HE.handleEnd h b)).piece.mfderiv_bijective
    hTopen (x := m) (by rw [hm]; exact hyT)
  have hzI' : z ∈ interior (Pr.rows.slim.rowSet (vlink.index (HE.handleEnd h b))) := by
    rw [← vlink.image_eq_rowSet, Vertex.image_eq_range_piece]
    exact hzI
  by_contra hne
  have hne' : (Sum.inl (vlink.index (HE.handleEnd h b)) : Pr.rows.slim.RowIndex ⊕ Bool) ≠
      Sum.inl (L.handleEndOwner h b) := fun h' => hne (Sum.inl_injective h')
  have hcover : T.tube e ∩ interior (Pr.rows.slim.rowSet (vlink.index (HE.handleEnd h b))) ⊆
      Pr.rows.slim.rowSet (L.handleEndOwner h b) ∪ Pr.rows.edge.edgePiece ∪ R.region := by
    rintro _ ⟨⟨x, hxB, rfl⟩, -⟩
    by_cases hY : (T.chart e (R.proj x)).2 ≤ 0
    · exact Or.inl (Or.inl ((T.vertex_side (e := e) (x := x) hxB).2 hY))
    · by_cases hX : (T.chart e (R.proj x)).1 ≤ 0
      · exact Or.inl (Or.inr (Pr.rows.edge.wholeComponent_subset_edgePiece _
          ((T.edge_side (e := e) (x := x) hxB).2 ⟨(not_le.1 hY).le, hX⟩)))
      · exact Or.inr ((T.region_side (e := e) (x := x) hxB).2
          ⟨(not_le.1 hX).le, (not_le.1 hY).le⟩)
  have hU := eq_empty_of_subset_union_three (hTopen.inter isOpen_interior)
    (Pr.rows.slim.isClosed_rowSet _) Pr.rows.edge.isClosed_edgePiece hcover
    ((Pr.rows.junctions.interiors_disjoint hne').mono_left inter_subset_right)
    ((Pr.rows.junctions.interiors_disjoint
      (show (Sum.inl (vlink.index (HE.handleEnd h b)) : Pr.rows.slim.RowIndex ⊕ Bool) ≠
        Sum.inr true by simp)).mono_left inter_subset_right)
    ((Pr.rows.junctions.interiors_disjoint
      (show (Sum.inl (vlink.index (HE.handleEnd h b)) : Pr.rows.slim.RowIndex ⊕ Bool) ≠
        Sum.inr false by simp)).mono_left inter_subset_right)
  have hmem : z ∈ T.tube e ∩ interior (Pr.rows.slim.rowSet (vlink.index (HE.handleEnd h b))) :=
    ⟨hzT, hzI'⟩
  rw [hU] at hmem
  exact hmem

theorem AdaptedEdgeRimData.handleEnd_index_eq {Pr : Prepared W E}
    {safe : SafeNeighbourhoods Pr.rows} (A : AdaptedEdgeRimData Pr safe)
    {V : VertexLayer W} (vlink : VertexModelLink Pr.rows V) {circ' : CircleRegion W}
    {S : SeamLayer W V circ'} {O : PortLayer W E V} {F : FaceLayer W E V S O}
    (HE : HandleEndLayer W V A.edges F) (h : Fin A.edges.handleCount) (b : Bool) :
    vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b :=
  A.labelled.handleEnd_index_eq vlink HE h b

theorem LabelledCornerCompatibility.handleEnd_eq_of_handleEndLayers {Pr : Prepared W E}
    {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibility Pr H circ K) {V : VertexLayer W}
    (vlink : VertexModelLink Pr.rows V) {circ₁ circ₂ : CircleRegion W} {S₁ : SeamLayer W V circ₁}
    {S₂ : SeamLayer W V circ₂} {O₁ O₂ : PortLayer W E V} {F₁ : FaceLayer W E V S₁ O₁}
    {F₂ : FaceLayer W E V S₂ O₂} (HE₁ : HandleEndLayer W V H F₁) (HE₂ : HandleEndLayer W V H F₂)
    (h : Fin H.handleCount) (b : Bool) : HE₁.handleEnd h b = HE₂.handleEnd h b :=
  vlink.index.injective
    ((L.handleEnd_index_eq vlink HE₁ h b).trans (L.handleEnd_index_eq vlink HE₂ h b).symm)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
