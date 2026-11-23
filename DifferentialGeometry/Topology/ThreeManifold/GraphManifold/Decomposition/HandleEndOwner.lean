module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.AdaptedEdgeRim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleFaceResidual
public import DifferentialGeometry.Topology.Separation.ClosedCover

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

theorem CornerCompatibility.handleEnd_index_eq {Pr : PreparedGraphManifoldRows W E}
    {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : CornerCompatibility Pr H circ K) {V : VertexLayer W}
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
    rw [← vlink.image_eq, Vertex.image_eq_range_piece]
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
    (Pr.rows.slim.isClosed_rowSet _) (Pr.rows.edge.proper Pr.rows.edge.cbase Pr.rows.edge.cbase_compact).isClosed hcover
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

theorem AdaptedEdgeRimWithLocalCorners.handleEnd_index_eq {Pr : PreparedGraphManifoldRows W E}
    {safe : SafeNeighbourhoods Pr.rows} (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    {V : VertexLayer W} (vlink : VertexModelLink Pr.rows V) {circ' : CircleRegion W}
    {S : SeamLayer W V circ'} {O : PortLayer W E V} {F : FaceLayer W E V S O}
    (HE : HandleEndLayer W V A.edges F) (h : Fin A.edges.handleCount) (b : Bool) :
    vlink.index (HE.handleEnd h b) = A.labelled.handleEndOwner h b :=
  A.labelled.handleEnd_index_eq vlink HE h b

theorem CornerCompatibility.handleEnd_eq_of_handleEndLayers {Pr : PreparedGraphManifoldRows W E}
    {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : CornerCompatibility Pr H circ K) {V : VertexLayer W}
    (vlink : VertexModelLink Pr.rows V) {circ₁ circ₂ : CircleRegion W} {S₁ : SeamLayer W V circ₁}
    {S₂ : SeamLayer W V circ₂} {O₁ O₂ : PortLayer W E V} {F₁ : FaceLayer W E V S₁ O₁}
    {F₂ : FaceLayer W E V S₂ O₂} (HE₁ : HandleEndLayer W V H F₁) (HE₂ : HandleEndLayer W V H F₂)
    (h : Fin H.handleCount) (b : Bool) : HE₁.handleEnd h b = HE₂.handleEnd h b :=
  vlink.index.injective
    ((L.handleEnd_index_eq vlink HE₁ h b).trans (L.handleEnd_index_eq vlink HE₂ h b).symm)

theorem LabelledCornerCompatibility.to_handleEnd_index_eq {Pr : Prepared W E}
    {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibility Pr H circ K) {V : VertexLayer W}
    (vlink : VertexModelLink Pr.rows V) {circ' : CircleRegion W} {S : SeamLayer W V circ'}
    {O : PortLayer W E V} {F : FaceLayer W E V S O} (HE : HandleEndLayer W V H F)
    (h : Fin H.handleCount) (b : Bool) :
    vlink.index (HE.handleEnd h b) = L.toCornerCompatibility.handleEndOwner h b ∧
      L.toCornerCompatibility.handleEndOwner h b = L.handleEndOwner h b :=
  ⟨L.toCornerCompatibility.handleEnd_index_eq vlink HE h b, L.to_handleEndOwner h b⟩

section Labelled

variable {Pr : PreparedGraphManifoldRows W E} {H : EdgeLayer W} {circ : CircleRegion W}
  {K : RimChartLayer W H circ}

theorem CornerCompatibility.endDisk_subset_residualSet
    (L : CornerCompatibility Pr H circ K) (h : Fin H.handleCount) (b : Bool) :
    (H.handle h).endDisk b ⊆
      Pr.rows.slim.residualSet (Pr.rows.junctions.horizontal (L.edgeLink.endOfHandle h b)) := by
  rw [L.edgeLink.endDisk_eq]
  exact Pr.rows.junctions.horizontal_disk _

variable {V : VertexLayer W} {circ' : CircleRegion W} {S : SeamLayer W V circ'}
  {O : PortLayer W E V} {F : FaceLayer W E V S O}
  {N : Pr.rows.SharedFace → TopologicalSpace.Opens W.Carrier}

theorem CornerCompatibility.face_handleFace_eq_residualSet
    (L : CornerCompatibility Pr H circ K) (vlink : VertexModelLink Pr.rows V)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V H F)
    (h : Fin H.handleCount) (b : Bool) :
    F.face (HE.handleFace h b) =
      Pr.rows.slim.residualSet (Pr.rows.junctions.horizontal (L.edgeLink.endOfHandle h b)) := by
  obtain ⟨m₁, hm₁⟩ := sf.exists_face_eq_image (HE.handleFace h b)
  obtain ⟨m₂, hm₂⟩ :=
    Pr.rows.exists_residualSet_eq_image (Pr.rows.junctions.horizontal (L.edgeLink.endOfHandle h b))
  have hP : (V.vertex (F.faceOwner (HE.handleFace h b))).piece =
      Pr.rows.rowPiece (Pr.rows.slim.residualOwner
        (Pr.rows.junctions.horizontal (L.edgeLink.endOfHandle h b))) := by
    rw [HE.handleFace_owner, vlink.vertex_piece, L.handleEnd_index_eq vlink HE h b]
    rfl
  obtain ⟨x, hx⟩ : ((H.handle h).endDisk b).Nonempty := ⟨_, ⟨⟨0, by simp⟩, rfl⟩⟩
  rw [hm₁, hm₂]
  refine ModelBoundaryFace.image_eq_of_meet hP ⟨x, ?_, ?_⟩
  · rw [← hm₁]
    exact HE.handleEnd_face h b hx
  · rw [← hm₂]
    exact L.endDisk_subset_residualSet h b hx

theorem CornerCompatibility.eq_handleFace_of_meet
    (L : CornerCompatibility Pr H circ K) (vlink : VertexModelLink Pr.rows V)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V H F)
    (h : Fin H.handleCount) (b : Bool) {f : Fin F.faceCount}
    (hown : vlink.index (F.faceOwner f) = L.handleEndOwner h b)
    (hmeet : (F.face f ∩ Pr.rows.slim.residualSet
      (Pr.rows.junctions.horizontal (L.edgeLink.endOfHandle h b))).Nonempty) :
    f = HE.handleFace h b := by
  refine sf.eq_of_faceOwner_eq_of_meet ?_ ?_
  · rw [HE.handleFace_owner]
    exact vlink.index.injective (hown.trans (L.handleEnd_index_eq vlink HE h b).symm)
  · rw [L.face_handleFace_eq_residualSet vlink sf HE h b]
    exact hmeet

theorem CornerCompatibility.existsUnique_face_residualSet
    (L : CornerCompatibility Pr H circ K) (vlink : VertexModelLink Pr.rows V)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V H F)
    (h : Fin H.handleCount) (b : Bool) :
    ∃! f : Fin F.faceCount, vlink.index (F.faceOwner f) = L.handleEndOwner h b ∧
      F.face f = Pr.rows.slim.residualSet
        (Pr.rows.junctions.horizontal (L.edgeLink.endOfHandle h b)) := by
  refine ⟨HE.handleFace h b, ⟨?_, L.face_handleFace_eq_residualSet vlink sf HE h b⟩, ?_⟩
  · rw [HE.handleFace_owner]
    exact L.handleEnd_index_eq vlink HE h b
  · rintro f ⟨hown, hface⟩
    refine L.eq_handleFace_of_meet vlink sf HE h b hown ?_
    rw [hface, inter_self]
    obtain ⟨x, hx⟩ : ((H.handle h).endDisk b).Nonempty := ⟨_, ⟨⟨0, by simp⟩, rfl⟩⟩
    exact ⟨x, L.endDisk_subset_residualSet h b hx⟩

theorem CornerCompatibility.faceEquiv_handleFace
    (L : CornerCompatibility Pr H circ K) (vlink : VertexModelLink Pr.rows V)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V H F)
    (h : Fin H.handleCount) (b : Bool) :
    (sf.faceEquiv (HE.handleFace h b)).1 = HE.handleEnd h b ∧
      vlink.index (sf.faceEquiv (HE.handleFace h b)).1 = L.handleEndOwner h b ∧
      (V.vertex (sf.faceEquiv (HE.handleFace h b)).1).piece.map ''
          (sf.faceEquiv (HE.handleFace h b)).2.1 =
        Pr.rows.slim.residualSet (Pr.rows.junctions.horizontal (L.edgeLink.endOfHandle h b)) := by
  have h1 : (sf.faceEquiv (HE.handleFace h b)).1 = HE.handleEnd h b :=
    (sf.faceEquiv_owner _).trans (HE.handleFace_owner h b)
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    exact L.handleEnd_index_eq vlink HE h b
  · rw [← sf.face_image]
    exact L.face_handleFace_eq_residualSet vlink sf HE h b

end Labelled

section Adapted

variable {Pr : PreparedGraphManifoldRows W E} {safe : SafeNeighbourhoods Pr.rows}
  {V : VertexLayer W} {circ' : CircleRegion W} {S : SeamLayer W V circ'}
  {O : PortLayer W E V} {F : FaceLayer W E V S O}
  {N : Pr.rows.SharedFace → TopologicalSpace.Opens W.Carrier}

theorem AdaptedEdgeRimWithLocalCorners.face_handleFace_eq_residualSet (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (vlink : VertexModelLink Pr.rows V) (sf : SeamFacesLink Pr.rows V vlink O S F N)
    (HE : HandleEndLayer W V A.edges F) (h : Fin A.edges.handleCount) (b : Bool) :
    F.face (HE.handleFace h b) = Pr.rows.slim.residualSet
      (Pr.rows.junctions.horizontal (A.labelled.edgeLink.endOfHandle h b)) :=
  A.labelled.face_handleFace_eq_residualSet vlink sf HE h b

theorem AdaptedEdgeRimWithLocalCorners.existsUnique_face_residualSet (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (vlink : VertexModelLink Pr.rows V) (sf : SeamFacesLink Pr.rows V vlink O S F N)
    (HE : HandleEndLayer W V A.edges F) (h : Fin A.edges.handleCount) (b : Bool) :
    ∃! f : Fin F.faceCount, vlink.index (F.faceOwner f) = A.labelled.handleEndOwner h b ∧
      F.face f = Pr.rows.slim.residualSet
        (Pr.rows.junctions.horizontal (A.labelled.edgeLink.endOfHandle h b)) :=
  A.labelled.existsUnique_face_residualSet vlink sf HE h b

theorem AdaptedEdgeRimWithLocalCorners.eq_handleFace_of_meet (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (vlink : VertexModelLink Pr.rows V) (sf : SeamFacesLink Pr.rows V vlink O S F N)
    (HE : HandleEndLayer W V A.edges F) (h : Fin A.edges.handleCount) (b : Bool)
    {f : Fin F.faceCount} (hown : vlink.index (F.faceOwner f) = A.labelled.handleEndOwner h b)
    (hmeet : (F.face f ∩ Pr.rows.slim.residualSet
      (Pr.rows.junctions.horizontal (A.labelled.edgeLink.endOfHandle h b))).Nonempty) :
    f = HE.handleFace h b :=
  A.labelled.eq_handleFace_of_meet vlink sf HE h b hown hmeet

end Adapted

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
