/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCutIncidence
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphResidualCover

@[expose] public section

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

theorem graphResidualCell_mono_of_incident {s t : Finset Ea}
    (hst : Incident s t) :
    graphResidualCell 𝒦 𝒦' s ⊆ graphResidualCell 𝒦 𝒦' t := by
  apply closure_mono
  apply sdiff_subset_sdiff_left
  exact image_mono (convexHull_min hst (convex_convexHull ℝ (t : Set Ea)))

variable [T2Space M]

theorem graphResidualCell_subset_carrierSupport {t : Finset Ea}
    (ht : t ∈ 𝒦.complex.faces) :
    graphResidualCell 𝒦 𝒦' t ⊆ CarrierSupport 𝒦 t := by
  obtain ⟨a, ha⟩ := 𝒦.complex.nonempty_of_mem_faces ht
  intro x hx
  exact mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr
    ⟨t, ⟨ht, ha⟩, graphResidualCell_subset_simplexBody ht hx⟩⟩

theorem graphResidualCell_inter_vertex_eq_empty_of_not_incident
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) (w : VertexIndex 𝒦 𝒦')
    (hnot : ¬ Incident w.1 t) :
    graphResidualCell 𝒦 𝒦' t ∩ graphVertexCell 𝒦 𝒦' w = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hxR, hxC⟩
  exact hnot ((graphVertexCell_inter_simplexBody_nonempty_iff hsub hmap w ht).mp
    ⟨x, hxC, graphResidualCell_subset_simplexBody ht hxR⟩)

theorem graphResidualCell_inter_split_eq_empty_of_not_incident
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) (e : EdgeIndex 𝒦 𝒦')
    (hnot : ¬ Incident e.1 t) :
    graphResidualCell 𝒦 𝒦' t ∩ graphSplitCell 𝒦 𝒦' e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hxR, hxC⟩
  exact hnot ((graphSplitCell_inter_simplexBody_nonempty_iff hsub hmap e ht).mp
    ⟨x, hxC, graphResidualCell_subset_simplexBody ht hxR⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M}

noncomputable def graphCutFamily (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U) :
    CutLabelOf 𝒦 𝒦' → Set M
  | .vertexBall w => graphVertexCell 𝒦 𝒦' w
  | .tetraBall t => graphResidualCell 𝒦 𝒦' t.1
  | .splitDisk e => graphSplitCell 𝒦 𝒦' e
  | .faceDisk s => graphResidualCell 𝒦 𝒦' s.1
  | .patch x => graphResidualCell 𝒦 𝒦' x.1.1.1 ∩
      graphVertexCell 𝒦 𝒦' x.1.2
  | .faceArc a => graphVertexCell 𝒦 𝒦' a.1.2 ∩
      graphResidualCell 𝒦 𝒦' a.1.1.1
  | .edgeArc i => graphResidualCell 𝒦 𝒦' i.1.1.1 ∩
      graphSplitCell 𝒦 𝒦' i.1.2
  | .markedPoint p => graphSplitCell 𝒦 𝒦' p.1.2 ∩
      graphResidualCell 𝒦 𝒦' p.1.1.1

variable [T2Space M] {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

private theorem section34GraphCutFamily_subset (l : CutLabelOf 𝒦 𝒦') :
    graphCutFamily 𝒦 𝒦' l ⊆ U := by
  have hV : ∀ w, graphVertexCell 𝒦 𝒦' w ⊆ U := fun w =>
    (graphVertexCell_subset_carrierSupport w).trans
      ((locallyFinite_carrierSupport 𝒦').1 w.1)
  have hE : ∀ e, graphSplitCell 𝒦 𝒦' e ⊆ U := by
    intro e
    rintro _ ⟨x, hx, rfl⟩
    exact 𝒦'.bijOn.mapsTo (splittingDisk_space_subset 𝒦'.complex e.2.1 hx)
  cases l with
  | vertexBall w => exact hV w
  | tetraBall t => exact graphResidualCell_subset t.2.1
  | splitDisk e => exact hE e
  | faceDisk s => exact graphResidualCell_subset s.2.1
  | patch x => exact inter_subset_left.trans (graphResidualCell_subset x.1.1.2.1)
  | faceArc a => exact inter_subset_left.trans (hV a.1.2)
  | edgeArc i => exact inter_subset_right.trans (hE i.1.2)
  | markedPoint p => exact inter_subset_left.trans (hE p.1.2)

private theorem locallyFinite_section34GraphCutFamily
    (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U) :
    ∀ x ∈ U, ∃ V ∈ 𝓝 x, {l : CutLabelOf 𝒦 𝒦' |
      (graphCutFamily 𝒦 𝒦' l ∩ V).Nonempty}.Finite := by
  classical
  intro x hx
  obtain ⟨Vv, hVv, hfv⟩ := locallyFinite_graphVertexCell 𝒦 𝒦' x hx
  obtain ⟨Ve, hVe, hfe⟩ := locallyFinite_graphSplitCell 𝒦 𝒦' x hx
  obtain ⟨Vf, hVf, hff⟩ := locallyFinite_graphResidualCell 𝒦 𝒦' 3 x hx
  obtain ⟨Vt, hVt, hft⟩ := locallyFinite_graphResidualCell 𝒦 𝒦' 4 x hx
  let Av := {w : VertexIndex 𝒦 𝒦' |
    (graphVertexCell 𝒦 𝒦' w ∩ Vv).Nonempty}
  let Ae := {e : EdgeIndex 𝒦 𝒦' |
    (graphSplitCell 𝒦 𝒦' e ∩ Ve).Nonempty}
  let Af := {s : SimplexIndex 𝒦 3 |
    (graphResidualCell 𝒦 𝒦' s.1 ∩ Vf).Nonempty}
  let At := {t : SimplexIndex 𝒦 4 |
    (graphResidualCell 𝒦 𝒦' t.1 ∩ Vt).Nonempty}
  have hfp : {p : PatchIndex 𝒦 𝒦' | p.1 ∈ At ×ˢ Av}.Finite :=
    (hft.prod hfv).preimage Subtype.val_injective.injOn
  have hfa : {a : ArcIndex 𝒦 𝒦' | a.1 ∈ Af ×ˢ Av}.Finite :=
    (hff.prod hfv).preimage Subtype.val_injective.injOn
  have hfi : {i : EdgeArcIndex 𝒦 𝒦' | i.1 ∈ At ×ˢ Ae}.Finite :=
    (hft.prod hfe).preimage Subtype.val_injective.injOn
  have hfm : {p : MarkIndex 𝒦 𝒦' | p.1 ∈ Af ×ˢ Ae}.Finite :=
    (hff.prod hfe).preimage Subtype.val_injective.injOn
  let F : Fin 8 → Set (CutLabelOf 𝒦 𝒦') :=
    ![Label.vertexBall '' Av, Label.tetraBall '' At,
      Label.splitDisk '' Ae, Label.faceDisk '' Af,
      Label.patch '' {p : PatchIndex 𝒦 𝒦' | p.1 ∈ At ×ˢ Av},
      Label.faceArc '' {a : ArcIndex 𝒦 𝒦' | a.1 ∈ Af ×ˢ Av},
      Label.edgeArc '' {i : EdgeArcIndex 𝒦 𝒦' | i.1 ∈ At ×ˢ Ae},
      Label.markedPoint '' {p : MarkIndex 𝒦 𝒦' | p.1 ∈ Af ×ˢ Ae}]
  have hF : ∀ i, (F i).Finite := by
    intro i
    fin_cases i
    · exact hfv.image _
    · exact hft.image _
    · exact hfe.image _
    · exact hff.image _
    · exact hfp.image _
    · exact hfa.image _
    · exact hfi.image _
    · exact hfm.image _
  refine ⟨(Vv ∩ Ve) ∩ (Vf ∩ Vt), Filter.inter_mem (Filter.inter_mem hVv hVe)
    (Filter.inter_mem hVf hVt), (Set.finite_iUnion hF).subset ?_⟩
  rintro l ⟨y, hy, hyV⟩
  cases l with
  | vertexBall w =>
    exact mem_iUnion.mpr ⟨0, mem_image_of_mem _ ⟨y, hy, hyV.1.1⟩⟩
  | tetraBall t =>
    exact mem_iUnion.mpr ⟨1, mem_image_of_mem _ ⟨y, hy, hyV.2.2⟩⟩
  | splitDisk e =>
    exact mem_iUnion.mpr ⟨2, mem_image_of_mem _ ⟨y, hy, hyV.1.2⟩⟩
  | faceDisk s =>
    exact mem_iUnion.mpr ⟨3, mem_image_of_mem _ ⟨y, hy, hyV.2.1⟩⟩
  | patch p =>
    exact mem_iUnion.mpr ⟨4, mem_image_of_mem _ ⟨⟨y, hy.1, hyV.2.2⟩, ⟨y, hy.2, hyV.1.1⟩⟩⟩
  | faceArc a =>
    exact mem_iUnion.mpr ⟨5, mem_image_of_mem _ ⟨⟨y, hy.2, hyV.2.1⟩, ⟨y, hy.1, hyV.1.1⟩⟩⟩
  | edgeArc i =>
    exact mem_iUnion.mpr ⟨6, mem_image_of_mem _ ⟨⟨y, hy.1, hyV.2.2⟩, ⟨y, hy.2, hyV.1.2⟩⟩⟩
  | markedPoint p =>
    exact mem_iUnion.mpr ⟨7, mem_image_of_mem _ ⟨⟨y, hy.2, hyV.2.1⟩, ⟨y, hy.1, hyV.1.2⟩⟩⟩

private theorem iUnion_section34GraphCutFamily [FiniteDimensional ℝ Ea]
    (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U)
    (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex) :
    (⋃ l, graphCutFamily 𝒦 𝒦' l) = U := by
  apply Subset.antisymm (iUnion_subset section34GraphCutFamily_subset)
  apply (eq_iUnion_graphVertexCell_union_residuals 𝒦 𝒦' hK).subset.trans
  refine union_subset (iUnion_subset fun w => ?_) (iUnion_subset fun t => ?_)
  · exact subset_iUnion (graphCutFamily 𝒦 𝒦') (.vertexBall w)
  · exact subset_iUnion (graphCutFamily 𝒦 𝒦') (.tetraBall t)

theorem graphCutFamily_source_clauses [FiniteDimensional ℝ Ea]
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex) :
    let src := graphCutFamily 𝒦 𝒦'
    (∀ x ∈ U, ∃ V ∈ 𝓝 x, {l | (src l ∩ V).Nonempty}.Finite) ∧
    (⋃ l, src l) = U ∧
    (∀ a : ArcIndex 𝒦 𝒦',
      src (.faceArc a) = src (.vertexBall a.1.2) ∩ src (.faceDisk a.1.1)) ∧
    (∀ p : MarkIndex 𝒦 𝒦',
      src (.markedPoint p) = src (.splitDisk p.1.2) ∩ src (.faceDisk p.1.1)) ∧
    (∀ x : PatchIndex 𝒦 𝒦',
      src (.patch x) = src (.tetraBall x.1.1) ∩ src (.vertexBall x.1.2)) ∧
    (∀ i : EdgeArcIndex 𝒦 𝒦',
      src (.edgeArc i) = src (.tetraBall i.1.1) ∩ src (.splitDisk i.1.2)) ∧
    (∀ (s : SimplexIndex 𝒦 3) (w : VertexIndex 𝒦 𝒦'),
      ¬ Incident w.1 s.1 → src (.faceDisk s) ∩ src (.vertexBall w) = ∅) ∧
    (∀ (s : SimplexIndex 𝒦 3) (e : EdgeIndex 𝒦 𝒦'),
      ¬ Incident e.1 s.1 → src (.faceDisk s) ∩ src (.splitDisk e) = ∅) ∧
    (∀ (t : SimplexIndex 𝒦 4) (w : VertexIndex 𝒦 𝒦'),
      ¬ Incident w.1 t.1 → src (.tetraBall t) ∩ src (.vertexBall w) = ∅) ∧
    (∀ (t : SimplexIndex 𝒦 4) (e : EdgeIndex 𝒦 𝒦'),
      ¬ Incident e.1 t.1 → src (.tetraBall t) ∩ src (.splitDisk e) = ∅) ∧
    (∀ l, ∃ m, dim m = 3 ∧ src l ⊆ src m) ∧
    (∀ s : SimplexIndex 𝒦 3, src (.faceDisk s) ⊆ simplexBody 𝒦 s.1) ∧
    (∀ t : SimplexIndex 𝒦 4, src (.tetraBall t) ⊆ CarrierSupport 𝒦 t.1) ∧
    (∀ w : VertexIndex 𝒦 𝒦', simplexBody 𝒦' w.1 ⊆ src (.vertexBall w)) ∧
    (∀ (w : VertexIndex 𝒦 𝒦') (e : EdgeIndex 𝒦 𝒦'),
      (src (.vertexBall w) ∩ src (.splitDisk e)).Nonempty → w.1 ⊆ e.1) ∧
    (∀ e : EdgeIndex 𝒦 𝒦', ∃ w w' : VertexIndex 𝒦 𝒦', w ≠ w' ∧
      (e.1 : Set Ea) = (w.1 : Set Ea) ∪ (w'.1 : Set Ea) ∧
        src (.splitDisk e) = src (.vertexBall w) ∩ src (.vertexBall w')) ∧
    (∀ (t : SimplexIndex 𝒦 4) (s : SimplexIndex 𝒦 3),
      Incident s.1 t.1 → src (.faceDisk s) ⊆ src (.tetraBall t)) ∧
    ∀ s : SimplexIndex 𝒦 3, ∃ t : SimplexIndex 𝒦 4,
      Incident s.1 t.1 := by
  have htop : ∀ s : SimplexIndex 𝒦 3, ∃ t : SimplexIndex 𝒦 4,
      Incident s.1 t.1 := by
    intro s
    obtain ⟨t, ht, hst, hcard⟩ := 𝒦.exists_face_superset_card_eq hK s.2.1
    exact ⟨⟨t, ht, hcard⟩, fun p hp => subset_convexHull ℝ _ (hst hp)⟩
  have hsplit : ∀ e : EdgeIndex 𝒦 𝒦', ∃ w : VertexIndex 𝒦 𝒦',
      graphSplitCell 𝒦 𝒦' e ⊆ graphVertexCell 𝒦 𝒦' w := by
    intro e
    obtain ⟨w, w', -, -, heq⟩ := exists_graphSplitCell_endpoints hsub hmap e
    exact ⟨w, heq.subset.trans inter_subset_left⟩
  have hdim : ∀ l : CutLabelOf 𝒦 𝒦', ∃ m, dim m = 3 ∧
      graphCutFamily 𝒦 𝒦' l ⊆ graphCutFamily 𝒦 𝒦' m := by
    intro l
    cases l with
    | vertexBall w => exact ⟨.vertexBall w, rfl, subset_rfl⟩
    | tetraBall t => exact ⟨.tetraBall t, rfl, subset_rfl⟩
    | splitDisk e =>
      obtain ⟨w, hw⟩ := hsplit e
      exact ⟨.vertexBall w, rfl, hw⟩
    | faceDisk s =>
      obtain ⟨t, ht⟩ := htop s
      exact ⟨.tetraBall t, rfl, graphResidualCell_mono_of_incident ht⟩
    | patch x => exact ⟨.tetraBall x.1.1, rfl, inter_subset_left⟩
    | faceArc a => exact ⟨.vertexBall a.1.2, rfl, inter_subset_left⟩
    | edgeArc i => exact ⟨.tetraBall i.1.1, rfl, inter_subset_left⟩
    | markedPoint p =>
      obtain ⟨w, hw⟩ := hsplit p.1.2
      exact ⟨.vertexBall w, rfl, inter_subset_left.trans hw⟩
  exact ⟨locallyFinite_section34GraphCutFamily 𝒦 𝒦', iUnion_section34GraphCutFamily 𝒦 𝒦' hK,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun s w => graphResidualCell_inter_vertex_eq_empty_of_not_incident
      hsub hmap s.2.1 w,
    fun s e => graphResidualCell_inter_split_eq_empty_of_not_incident
      hsub hmap s.2.1 e,
    fun t w => graphResidualCell_inter_vertex_eq_empty_of_not_incident
      hsub hmap t.2.1 w,
    fun t e => graphResidualCell_inter_split_eq_empty_of_not_incident
      hsub hmap t.2.1 e,
    hdim, fun s => graphResidualCell_subset_simplexBody s.2.1,
    fun t => graphResidualCell_subset_carrierSupport t.2.1,
    simplexBody_subset_graphVertexCell,
    vertex_subset_edge_of_graphVertexCell_inter_splitCell_nonempty hsub hmap,
    exists_graphSplitCell_endpoints hsub hmap,
    fun _ _ => graphResidualCell_mono_of_incident, htop⟩

end DifferentialGeometry.Topology.PiecewiseLinear
