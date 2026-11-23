module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactCellSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualIncidence
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualOuterSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTetraBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTraceIncidence
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellSubgraph
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactResidualRecognition
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactEdgeTraces
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactTriangleTraces
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexGeometry

@[expose] public section

section CompactDualSource

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem compactCutStep_dim_lt
    {K K' : Geometry.SimplicialComplex ℝ E3} (m l : CompactLabelOf K K')
    (h : CompactCutStep m l) : boundedDim m < boundedDim l := by
  cases m <;> cases l <;> simp_all only [CompactCutStep, boundedDim] <;>
    omega

theorem compactVertexIndex_subset_vertexBall
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (w : CompactVertexIndex K K) :
    (w.1 : Set E3) ⊆ compactDualVertexBall M K w := by
  classical
  let L := restrict K (compactGraphSkeleton K)
  have hvL : {w.1.centroid ℝ id} ∈ L.faces := by
    rw [singleton_centroid_eq_compactVertexIndex w]
    exact ⟨w.2.1, w.2.2.2⟩
  have hv := mem_graphDualCell_space_of_singleton_mem M L
    ((restrict_faces_subset K _).trans hKM) hvL
  rw [← singleton_centroid_eq_compactVertexIndex w, Finset.coe_singleton,
    singleton_subset_iff]
  exact hv

theorem compactDualVertexBall_inter_convexHull_eq_empty
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (w : CompactVertexIndex K K) {s : Finset E3} (hs : s ∈ K.faces)
    (hws : ¬ Incident w.1 s) :
    compactDualVertexBall M K w ∩ convexHull ℝ (s : Set E3) = ∅ := by
  classical
  apply graphDualCell_space_inter_convexHull_eq_empty _
    (hKM (centroid_mem_vertices_compactVertexIndex w)) (hKM hs)
  intro hw
  apply hws
  rw [Incident, ← singleton_centroid_eq_compactVertexIndex w,
    Finset.coe_singleton, singleton_subset_iff]
  exact subset_convexHull ℝ _ hw

theorem compactDualSplitDisk_inter_convexHull_eq_empty
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (e : CompactEdgeIndex K K) {s : Finset E3} (hs : s ∈ K.faces)
    (hes : ¬ Incident e.1 s) :
    compactDualSplitDisk M K hKM e ∩ convexHull ℝ (s : Set E3) = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hxe, hxs⟩
  have hsub := subset_of_mem_dualCell_of_mem_convexHull M (hKM e.2.1) (hKM hs)
    (splittingDisk_space_subset_dualCell M (hKM e.2.1) hxe) hxs
  exact hes ((Finset.coe_subset.mpr hsub).trans (subset_convexHull ℝ _))

theorem compactDualVertexBall_splitDisk_incidence
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (w : CompactVertexIndex K K) (e : CompactEdgeIndex K K)
    (h : (compactDualVertexBall M K w ∩ compactDualSplitDisk M K hKM e).Nonempty) :
    w.1 ⊆ e.1 :=
  compact_vertex_split_incidence hKM w e
    (singleton_centroid_eq_compactVertexIndex w).symm h

theorem compactDualSplitDisk_eq_inter_vertexBalls
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (e : CompactEdgeIndex K K) :
    ∃ w w' : CompactVertexIndex K K, w ≠ w' ∧
      (e.1 : Set E3) = (w.1 : Set E3) ∪ (w'.1 : Set E3) ∧
      compactDualSplitDisk M K hKM e =
        compactDualVertexBall M K w ∩ compactDualVertexBall M K w' := by
  classical
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp e.2.2.1
  have hue : u ∈ e.1 := by rw [he]; simp
  have hve : v ∈ e.1 := by rw [he]; simp
  have huK : {u} ∈ K.faces := K.down_closed e.2.1
    (Finset.singleton_subset_iff.mpr hue) (Finset.singleton_nonempty u)
  have hvK : {v} ∈ K.faces := K.down_closed e.2.1
    (Finset.singleton_subset_iff.mpr hve) (Finset.singleton_nonempty v)
  let w : CompactVertexIndex K K := ⟨{u}, huK, by simp,
    convexHull_subset_compactGraphSkeleton huK (by simp)⟩
  let w' : CompactVertexIndex K K := ⟨{v}, hvK, by simp,
    convexHull_subset_compactGraphSkeleton hvK (by simp)⟩
  refine ⟨w, w', ?_, ?_, ?_⟩
  · intro h
    have hval := congrArg Subtype.val h
    exact huv (Finset.singleton_injective hval)
  · simp only [w, w', he, Finset.coe_insert, Finset.coe_singleton, singleton_union]
  · let L := restrict K (compactGraphSkeleton K)
    have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
    have hEq := graphDualCell_space_inter_of_mem M L hLM
      (fun _ hs => card_le_two_of_mem_restrict_compactGraphSkeleton hs)
      (show e.1 ∈ L.faces from ⟨e.2.1, e.2.2.2⟩) hue hve huv
    simpa only [compactDualVertexBall, compactDualSplitDisk, w, w',
      Finset.centroid_singleton, id_eq] using hEq.symm

theorem compactDualCutCell_subset_top_cell
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (l : CompactLabelOf K K) :
    ∃ m : CompactLabelOf K K, boundedDim m = 3 ∧
      compactDualCutCell M K hKM l ⊆ compactDualCutCell M K hKM m := by
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  have hE (e : CompactEdgeIndex K K) :
      ∃ w : CompactVertexIndex K K,
        compactDualSplitDisk M K hKM e ⊆ compactDualVertexBall M K w := by
    obtain ⟨w, w', -, -, hEq⟩ := compactDualSplitDisk_eq_inter_vertexBalls M K hKM e
    exact ⟨w, hEq.subset.trans inter_subset_left⟩
  cases l with
  | vertexBall w => exact ⟨.vertexBall w, rfl, subset_rfl⟩
  | tetraBall t => exact ⟨.tetraBall t, rfl, subset_rfl⟩
  | splitDisk e =>
    obtain ⟨w, hw⟩ := hE e
    exact ⟨.vertexBall w, rfl, hw⟩
  | faceDisk s =>
    obtain ⟨t, ht, hst, htc⟩ := hK.exists_face_superset_card_eq s.2.1
    let t' : CompactSimplexIndex K 4 := ⟨t, ht, htc⟩
    refine ⟨.tetraBall t', rfl, ?_⟩
    exact compact_face_disk_subset_residual_ball s t'
      ((Finset.coe_subset.mpr hst).trans (subset_convexHull ℝ _))
  | patch x => exact ⟨.tetraBall x.1.1, rfl, inter_subset_left⟩
  | faceArc a => exact ⟨.vertexBall a.1.2, rfl, inter_subset_left⟩
  | edgeArc i => exact ⟨.tetraBall i.1.1, rfl, inter_subset_left⟩
  | markedPoint p =>
    obtain ⟨w, hw⟩ := hE p.1.2
    exact ⟨.vertexBall w, rfl, inter_subset_left.trans hw⟩
  | outerFace o =>
    have hc := isClosed_compactDualVertexBall M K o.1
    exact ⟨.vertexBall o.1, rfl, closure_minimal (sdiff_subset.trans hc.frontier_subset) hc⟩
  | outerArc q =>
    obtain ⟨w, hw⟩ := hE q.1
    refine ⟨.vertexBall w, rfl, Subset.trans ?_ hw⟩
    exact closure_minimal (sdiff_subset.trans (boundaryComplex_space_subset 2 _))
      (isClosed_compactDualSplitDisk M K hKM q.1)

end DifferentialGeometry.Topology.PiecewiseLinear

end CompactDualSource

section CompactDualSplitSeparation

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualCutBoundary_splitDisk_eq_inter_frontier
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (e : CompactEdgeIndex K K) :
    compactDualCutBoundary M K hKM (.splitDisk e) =
      compactDualSplitDisk M K hKM e ∩ frontier (compactDualNeighborhood M K) := by
  let L := restrict K (compactGraphSkeleton K)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have heL : e.1 ∈ L.faces := ⟨e.2.1, e.2.2.2⟩
  have hLi : ∀ v ∈ L.vertices, v ∈ interior M.space := by
    intro v hv
    exact hint (K.convexHull_subset_space hv.1 (subset_convexHull ℝ _
      (Finset.mem_singleton_self v)))
  obtain ⟨r, hr, hrim⟩ :=
    hM.exists_isPLHomeomorphOn_splittingDisk_inter_frontier (n := 2) (k := 1)
      (show Module.finrank ℝ E3 = 2 + 1 from finrank_euclideanSpace_fin)
      hLM hLi heL e.2.2.1 (by decide) (fun s hs => by
        rw [e.2.2.1]
        exact card_le_two_of_mem_restrict_compactGraphSkeleton hs)
  have hlocal : IsPLCellOn 2 (compactDualSplitDisk M K hKM e)
      (r '' stdSimplexBoundary 2) := isPLCellOn_id_of_isPLBall hr
  have hbd := (isPLCellOn_compactDualSplitDisk M K hKM hM e).boundary_eq hlocal
  have hverts : L.vertices = K.vertices :=
    vertices_eq_setOf_restrict_compactGraphSkeleton.symm
  rw [hbd]
  rw [hverts] at hrim
  exact hrim.symm

open Classical in
theorem compactDualSplitDisk_inter_residual_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (e : CompactEdgeIndex K K) (s : Finset E3) :
    compactDualSplitDisk M K hKM e ∩ compactDualResidualCell M K s ⊆
      compactDualCutBoundary M K hKM (.splitDisk e) := by
  have havoid : compactDualResidualCell M K s ⊆
      (interior (compactDualNeighborhood M K))ᶜ := by
    apply closure_minimal
    · exact fun _ hx hxi => hx.2 (interior_subset hxi)
    · exact isOpen_interior.isClosed_compl
  rw [compactDualCutBoundary_splitDisk_eq_inter_frontier M K hM hKM hint e]
  rintro x ⟨hxD, hxR⟩
  exact ⟨hxD, subset_closure (compactDualSplitDisk_subset_neighborhood M K hKM e hxD),
    havoid hxR⟩

open Classical in
theorem compactDualSplitDisk_inter_cell_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (e : CompactEdgeIndex K K)
    (l : CompactLabelOf K K) (hl : boundedDim l ≤ 2)
    (hne : .splitDisk e ≠ l) :
    compactDualSplitDisk M K hKM e ∩ compactDualCutCell M K hKM l ⊆
      compactDualCutBoundary M K hKM (.splitDisk e) ∪ compactDualCutBoundary M K hKM l := by
  intro x hx
  cases l with
  | vertexBall w => simp [boundedDim] at hl
  | tetraBall t => simp [boundedDim] at hl
  | splitDisk f =>
    exact (Set.disjoint_left.mp (disjoint_compactDualSplitDisk M K hKM e f
      (fun h => hne (congrArg BoundedLabel.splitDisk h))) hx.1 hx.2).elim
  | faceDisk s =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e s.1 hx)
  | patch p =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e
      p.1.1.1 ⟨hx.1, hx.2.1⟩)
  | faceArc a =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e
      a.1.1.1 ⟨hx.1, hx.2.2⟩)
  | edgeArc i =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e
      i.1.1.1 ⟨hx.1, hx.2.1⟩)
  | markedPoint p =>
    exact Or.inl (compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint e
      p.1.1.1 ⟨hx.1, hx.2.2⟩)
  | outerFace o =>
    exact Or.inr (compactDualOuterFace_inter_cell_subset_boundary M K hM hK hKM hint o
      (.splitDisk e) (by simp [boundedDim]) (by simp) ⟨hx.2, hx.1⟩)
  | outerArc q =>
    by_cases heq : e = q.1
    · subst e
      exact Or.inl (compactDualOuterArc_subset_splitBoundary M K hKM q hx.2)
    · exact (Set.disjoint_left.mp (disjoint_compactDualSplitDisk M K hKM e q.1 heq) hx.1
        (compactDualOuterArc_subset_splitDisk M K hKM q hx.2)).elim

end DifferentialGeometry.Topology.PiecewiseLinear

end CompactDualSplitSeparation

section CompactDualTraceInteriors

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem compact_vertex_subset_edge_of_mem
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (w : CompactVertexIndex K K) (e : CompactEdgeIndex K K) {x : E3}
    (hxV : x ∈ compactDualVertexBall M K w) (hxD : x ∈ compactDualSplitDisk M K hKM e) :
    w.1 ⊆ e.1 :=
  compact_vertex_split_incidence hKM w e (singleton_centroid_eq_compactVertexIndex w).symm
    ⟨x, hxV, hxD⟩

private theorem compact_face_eq_of_mem
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces] (hKM : K.faces ⊆ M.faces)
    (s t : CompactSimplexIndex K 3) {x : E3}
    (hxs : x ∈ compactDualResidualCell M K s.1) (hxt : x ∈ compactDualResidualCell M K t.1) :
    s = t := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_compactDualFaceDisk M K hKM s t hne) hxs hxt

private theorem compact_edge_eq_of_mem
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (e f : CompactEdgeIndex K K) {x : E3}
    (hxe : x ∈ compactDualSplitDisk M K hKM e) (hxf : x ∈ compactDualSplitDisk M K hKM f) :
    e = f := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_compactDualSplitDisk M K hKM e f hne) hxe hxf

open Classical in
theorem compactDualPatch_inter_patch_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (p q : CompactPatchIndex K K) (hpq : p ≠ q) :
    compactDualCutCell M K hKM (.patch p) ∩ compactDualCutCell M K hKM (.patch q) ⊆
      compactDualCutBoundary M K hKM (.patch p) ∪
        compactDualCutBoundary M K hKM (.patch q) := by
  intro x hx
  by_cases ht : p.1.1 = q.1.1
  · have hw : p.1.2 ≠ q.1.2 := fun h => hpq (Subtype.ext (Prod.ext ht h))
    obtain ⟨e, hxE⟩ := mem_iUnion.mp
      (compactDualVertexBall_inter_subset_splitDisks M K hKM p.1.2 q.1.2 hw
        ⟨hx.1.2, hx.2.2⟩)
    have hinc := incident_of_nonempty_compactDualSplitDisk_inter_residual
      M K hKM e p.1.1.2.1 ⟨x, hxE, hx.1.1⟩
    let i : CompactEdgeArcIndex K K := ⟨(p.1.1, e), hinc⟩
    have hwe := compact_vertex_subset_edge_of_mem M K hKM p.1.2 e hx.1.2 hxE
    exact Or.inl (hstep (.edgeArc i) (.patch p) ⟨rfl, hwe⟩ ⟨hx.1.1, hxE⟩)
  · obtain ⟨s, hs, -, hxS⟩ := exists_compact_faceDisk_of_tetra_inter M K hKM
      p.1.1 q.1.1 ht ⟨hx.1.1, hx.2.1⟩
    have hinc := incident_of_nonempty_compactDualVertexBall_inter_faceDisk
      M K hKM p.1.2 s ⟨x, hx.1.2, hxS⟩
    let a : CompactArcIndex K K := ⟨(s, p.1.2), hinc⟩
    exact Or.inl (hstep (.faceArc a) (.patch p) ⟨rfl, hs⟩ ⟨hx.1.2, hxS⟩)

open Classical in
theorem compactDualPatch_inter_faceArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (p : CompactPatchIndex K K) (a : CompactArcIndex K K) :
    compactDualCutCell M K hKM (.patch p) ∩ compactDualCutCell M K hKM (.faceArc a) ⊆
      compactDualCutBoundary M K hKM (.patch p) ∪
        compactDualCutBoundary M K hKM (.faceArc a) := by
  intro x hx
  by_cases hw : p.1.2 = a.1.2
  · have hinc := incident_of_nonempty_compactDualFaceDisk_inter_residual
      M K hKM a.1.1 p.1.1.2.1 ⟨x, hx.2.2, hx.1.1⟩
    exact Or.inl (hstep (.faceArc a) (.patch p) ⟨hw.symm, hinc⟩ hx.2)
  · obtain ⟨e, hxE⟩ := mem_iUnion.mp
      (compactDualVertexBall_inter_subset_splitDisks M K hKM p.1.2 a.1.2 hw
        ⟨hx.1.2, hx.2.1⟩)
    have hinc := incident_of_nonempty_compactDualSplitDisk_inter_residual
      M K hKM e a.1.1.2.1 ⟨x, hxE, hx.2.2⟩
    let q : CompactMarkIndex K K := ⟨(a.1.1, e), hinc⟩
    have hwe := compact_vertex_subset_edge_of_mem M K hKM a.1.2 e hx.2.1 hxE
    exact Or.inr (hstep (.markedPoint q) (.faceArc a) ⟨rfl, hwe⟩ ⟨hxE, hx.2.2⟩)

open Classical in
theorem compactDualPatch_inter_edgeArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (p : CompactPatchIndex K K) (i : CompactEdgeArcIndex K K) :
    compactDualCutCell M K hKM (.patch p) ∩ compactDualCutCell M K hKM (.edgeArc i) ⊆
      compactDualCutBoundary M K hKM (.patch p) ∪
        compactDualCutBoundary M K hKM (.edgeArc i) := by
  intro x hx
  by_cases ht : p.1.1 = i.1.1
  · have hwe := compact_vertex_subset_edge_of_mem M K hKM p.1.2 i.1.2 hx.1.2 hx.2.2
    exact Or.inl (hstep (.edgeArc i) (.patch p) ⟨ht.symm, hwe⟩ hx.2)
  · obtain ⟨s, -, hs, hxS⟩ := exists_compact_faceDisk_of_tetra_inter M K hKM
      p.1.1 i.1.1 ht ⟨hx.1.1, hx.2.1⟩
    have hinc := incident_of_nonempty_compactDualSplitDisk_inter_residual
      M K hKM i.1.2 s.2.1 ⟨x, hx.2.2, hxS⟩
    let q : CompactMarkIndex K K := ⟨(s, i.1.2), hinc⟩
    exact Or.inr (hstep (.markedPoint q) (.edgeArc i) ⟨rfl, hs⟩ ⟨hx.2.2, hxS⟩)

open Classical in
theorem compactDualPatch_inter_markedPoint_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (p : CompactPatchIndex K K) (q : CompactMarkIndex K K) :
    compactDualCutCell M K hKM (.patch p) ∩ compactDualCutCell M K hKM (.markedPoint q) ⊆
      compactDualCutBoundary M K hKM (.patch p) ∪
        compactDualCutBoundary M K hKM (.markedPoint q) := by
  intro x hx
  have hinc := incident_of_nonempty_compactDualSplitDisk_inter_residual
    M K hKM q.1.2 p.1.1.2.1 ⟨x, hx.2.1, hx.1.1⟩
  let i : CompactEdgeArcIndex K K := ⟨(p.1.1, q.1.2), hinc⟩
  have hwe := compact_vertex_subset_edge_of_mem M K hKM p.1.2 q.1.2 hx.1.2 hx.2.1
  exact Or.inl (hstep (.edgeArc i) (.patch p) ⟨rfl, hwe⟩ ⟨hx.1.1, hx.2.1⟩)

open Classical in
theorem compactDualFaceArc_inter_faceArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (a b : CompactArcIndex K K) (hab : a ≠ b) :
    compactDualCutCell M K hKM (.faceArc a) ∩ compactDualCutCell M K hKM (.faceArc b) ⊆
      compactDualCutBoundary M K hKM (.faceArc a) ∪
        compactDualCutBoundary M K hKM (.faceArc b) := by
  intro x hx
  have hs := compact_face_eq_of_mem M K hKM a.1.1 b.1.1 hx.1.2 hx.2.2
  have hw : a.1.2 ≠ b.1.2 := fun h => hab (Subtype.ext (Prod.ext hs h))
  obtain ⟨e, hxE⟩ := mem_iUnion.mp
    (compactDualVertexBall_inter_subset_splitDisks M K hKM a.1.2 b.1.2 hw
      ⟨hx.1.1, hx.2.1⟩)
  have hinc := incident_of_nonempty_compactDualSplitDisk_inter_residual
    M K hKM e a.1.1.2.1 ⟨x, hxE, hx.1.2⟩
  let p : CompactMarkIndex K K := ⟨(a.1.1, e), hinc⟩
  have hwe := compact_vertex_subset_edge_of_mem M K hKM a.1.2 e hx.1.1 hxE
  exact Or.inl (hstep (.markedPoint p) (.faceArc a) ⟨rfl, hwe⟩ ⟨hxE, hx.1.2⟩)

open Classical in
theorem compactDualFaceArc_inter_edgeArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (a : CompactArcIndex K K) (i : CompactEdgeArcIndex K K) :
    compactDualCutCell M K hKM (.faceArc a) ∩ compactDualCutCell M K hKM (.edgeArc i) ⊆
      compactDualCutBoundary M K hKM (.faceArc a) ∪
        compactDualCutBoundary M K hKM (.edgeArc i) := by
  intro x hx
  have hinc := incident_of_nonempty_compactDualSplitDisk_inter_residual
    M K hKM i.1.2 a.1.1.2.1 ⟨x, hx.2.2, hx.1.2⟩
  let p : CompactMarkIndex K K := ⟨(a.1.1, i.1.2), hinc⟩
  have hwe := compact_vertex_subset_edge_of_mem M K hKM a.1.2 i.1.2 hx.1.1 hx.2.2
  exact Or.inl (hstep (.markedPoint p) (.faceArc a) ⟨rfl, hwe⟩ ⟨hx.2.2, hx.1.2⟩)

open Classical in
theorem compactDualFaceArc_inter_markedPoint_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (a : CompactArcIndex K K) (p : CompactMarkIndex K K) :
    compactDualCutCell M K hKM (.faceArc a) ∩ compactDualCutCell M K hKM (.markedPoint p) ⊆
      compactDualCutBoundary M K hKM (.faceArc a) ∪
        compactDualCutBoundary M K hKM (.markedPoint p) := by
  intro x hx
  have hs := compact_face_eq_of_mem M K hKM p.1.1 a.1.1 hx.2.2 hx.1.2
  have hwe := compact_vertex_subset_edge_of_mem M K hKM a.1.2 p.1.2 hx.1.1 hx.2.1
  exact Or.inl (hstep (.markedPoint p) (.faceArc a) ⟨hs, hwe⟩ hx.2)

open Classical in
theorem compactDualEdgeArc_inter_edgeArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (i j : CompactEdgeArcIndex K K) (hij : i ≠ j) :
    compactDualCutCell M K hKM (.edgeArc i) ∩ compactDualCutCell M K hKM (.edgeArc j) ⊆
      compactDualCutBoundary M K hKM (.edgeArc i) ∪
        compactDualCutBoundary M K hKM (.edgeArc j) := by
  intro x hx
  have he := compact_edge_eq_of_mem M K hKM i.1.2 j.1.2 hx.1.2 hx.2.2
  have ht : i.1.1 ≠ j.1.1 := fun h => hij (Subtype.ext (Prod.ext h he))
  obtain ⟨s, hs, -, hxS⟩ := exists_compact_faceDisk_of_tetra_inter M K hKM
    i.1.1 j.1.1 ht ⟨hx.1.1, hx.2.1⟩
  have hinc := incident_of_nonempty_compactDualSplitDisk_inter_residual
    M K hKM i.1.2 s.2.1 ⟨x, hx.1.2, hxS⟩
  let p : CompactMarkIndex K K := ⟨(s, i.1.2), hinc⟩
  exact Or.inl (hstep (.markedPoint p) (.edgeArc i) ⟨rfl, hs⟩ ⟨hx.1.2, hxS⟩)

open Classical in
theorem compactDualEdgeArc_inter_markedPoint_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (i : CompactEdgeArcIndex K K) (p : CompactMarkIndex K K) :
    compactDualCutCell M K hKM (.edgeArc i) ∩ compactDualCutCell M K hKM (.markedPoint p) ⊆
      compactDualCutBoundary M K hKM (.edgeArc i) ∪
        compactDualCutBoundary M K hKM (.markedPoint p) := by
  intro x hx
  have he := compact_edge_eq_of_mem M K hKM p.1.2 i.1.2 hx.2.1 hx.1.2
  have hinc := incident_of_nonempty_compactDualFaceDisk_inter_residual
    M K hKM p.1.1 i.1.1.2.1 ⟨x, hx.2.2, hx.1.1⟩
  exact Or.inl (hstep (.markedPoint p) (.edgeArc i) ⟨he, hinc⟩ hx.2)

open Classical in
theorem compactDualMarkedPoint_inter_markedPoint_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces] (hKM : K.faces ⊆ M.faces)
    (p q : CompactMarkIndex K K) (hpq : p ≠ q) :
    compactDualCutCell M K hKM (.markedPoint p) ∩ compactDualCutCell M K hKM (.markedPoint q) ⊆
      compactDualCutBoundary M K hKM (.markedPoint p) ∪
        compactDualCutBoundary M K hKM (.markedPoint q) := by
  intro x hx
  have hs := compact_face_eq_of_mem M K hKM p.1.1 q.1.1 hx.1.2 hx.2.2
  have he := compact_edge_eq_of_mem M K hKM p.1.2 q.1.2 hx.1.1 hx.2.1
  exact (hpq (Subtype.ext (Prod.ext hs he))).elim

end DifferentialGeometry.Topology.PiecewiseLinear

end CompactDualTraceInteriors

section CompactDualTraces

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem face_subset_of_incident {K : Geometry.SimplicialComplex ℝ E3}
    {e s : Finset E3} (he : e ∈ K.faces) (hs : s ∈ K.faces)
    (h : Incident e s) : e ⊆ s := by
  classical
  intro v hv
  have hvK := K.down_closed he (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)
  exact (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hvK hs).mp (h hv)

open Classical in
theorem exists_subcomplex_compactDualFaceArc
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (a : CompactArcIndex K K) :
    ∃ G : Geometry.SimplicialComplex ℝ E3, G.faces ⊆ (secondDerived M).faces ∧
      G.space = compactDualCutCell M K hKM (.faceArc a) ∧ IsPLBall 1 G.space := by
  let s := a.1.1
  let w := a.1.2
  let v := w.1.centroid ℝ id
  let S := restrict M (convexHull ℝ (s.1 : Set E3))
  let L := restrict K (compactGraphSkeleton K)
  let H := restrict L S.space
  have hsM : s.1 ∈ M.faces := hKM s.2.1
  have hSM : S.faces ⊆ M.faces := restrict_faces_subset _ _
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset _ _).trans hKM
  have hsS : s.1 ∈ S.faces := ⟨hsM, subset_rfl⟩
  have hmax : ∀ r ∈ S.faces, r ⊆ s.1 :=
    fun r hr => ((mem_restrict_convexHull_faces_iff M hsM).mp hr).2
  have hwsub : w.1 ⊆ s.1 := face_subset_of_incident w.2.1 s.2.1 a.2
  have hvS : {v} ∈ S.faces := by
    change {w.1.centroid ℝ id} ∈ S.faces
    rw [singleton_centroid_eq_compactVertexIndex w]
    exact (mem_restrict_convexHull_faces_iff M hsM).mpr
      ⟨K.nonempty_of_mem_faces w.2.1, hwsub⟩
  have hvs : v ∈ s.1 := hmax {v} hvS (Finset.mem_singleton_self _)
  have hH : ∀ r, r ∈ H.faces ↔ r ∈ S.faces ∧ r ≠ s.1 := by
    intro r
    constructor
    · intro hr
      have hrS : r ∈ S.faces :=
        ((mem_restrict_faces_iff_of_faces_subset M L S hLM hSM).mp hr).2
      have hrc := card_le_two_of_mem_restrict_compactGraphSkeleton hr.1
      refine ⟨hrS, fun heq => ?_⟩
      rw [heq, s.2.2] at hrc
      omega
    · rintro ⟨hrS, hrne⟩
      have hrs := hmax r hrS
      have hrK := K.down_closed s.2.1 hrs (S.nonempty_of_mem_faces hrS)
      have hrc : r.card ≤ 2 := by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hrs, hrne⟩)
        rw [s.2.2] at hlt
        omega
      exact ⟨⟨hrK, convexHull_subset_compactGraphSkeleton hrK hrc⟩,
        S.convexHull_subset_space hrS⟩
  let G := @upperLink E3 _ _ (Classical.decEq E3) (dualCell S {v} hvS)
    {s.1.centroid ℝ id}
  have hGS : G.faces ⊆ (@secondDerived E3 _ _ (Classical.decEq E3) S).faces :=
    (@upperLink_faces_subset E3 _ _ (Classical.decEq E3) _ _).trans
      (@barycentricSubdivision_faces_subset E3 _ _ (Classical.decEq E3) _ _
        (dualCell_faces_subset S hvS))
  have hGMc := hGS.trans
    (@secondDerived_faces_subset E3 _ _ (Classical.decEq E3) _ _ hSM)
  have hR : @secondDerived E3 _ _ (Classical.decEq E3) M = secondDerived M :=
    congrArg (fun d : DecidableEq E3 => @secondDerived E3 _ _ d M)
      (Subsingleton.elim _ _)
  have hGM : G.faces ⊆ (secondDerived M).faces := hR ▸ hGMc
  let _ : Finite S.faces := (restrict_faces_finite M _).to_subtype
  have htrace : compactDualCutCell M K hKM (.faceArc a) = G.space := by
    change (graphDualCell M L v).space ∩ compactDualResidualCell M K s.1 = _
    rw [compactDualResidualCell_eq_derived_triangle M K hKM s]
    calc
      _ = ((graphDualCell M L v).space ∩ S.space) ∩
          (derivedNeighborhoodCell S s.1).space := by
        ext x
        exact ⟨fun h => ⟨⟨h.1, derivedNeighborhoodCell_space_subset S s.1 h.2⟩, h.2⟩,
          fun h => ⟨h.1.1, h.2⟩⟩
      _ = (graphDualCell S H v).space ∩ (derivedNeighborhoodCell S s.1).space := by
        rw [graphDualCell_space_inter_subcomplex_restrict M S L hSM hLM hvS]
      _ = _ := graphDualCell_inter_derivedNeighborhoodCell_eq_upperLink S H hvS hsS hH
  refine ⟨G, hGM, htrace.symm, ?_⟩
  rw [← graphDualCell_inter_derivedNeighborhoodCell_eq_upperLink S H hvS hsS hH]
  exact isPLBall_graphDualCell_inter_triangleCell S H hsS hvs s.2.2 hmax hH

open Classical in
theorem exists_subcomplex_compactDualEdgeArc
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (i : CompactEdgeArcIndex K K) :
    ∃ G : Geometry.SimplicialComplex ℝ E3, G.faces ⊆ (secondDerived M).faces ∧
      G.space = compactDualCutCell M K hKM (.edgeArc i) ∧ IsPLBall 1 G.space := by
  let t := i.1.1
  let e := i.1.2
  let S := restrict M (convexHull ℝ (t.1 : Set E3))
  have htM : t.1 ∈ M.faces := hKM t.2.1
  have hSM : S.faces ⊆ M.faces := restrict_faces_subset _ _
  have htS : t.1 ∈ S.faces := ⟨htM, subset_rfl⟩
  have het : e.1 ⊆ t.1 := face_subset_of_incident e.2.1 t.2.1 i.2
  have heS : e.1 ∈ S.faces := (mem_restrict_convexHull_faces_iff M htM).mpr
    ⟨K.nonempty_of_mem_faces e.2.1, het⟩
  have hmax : ∀ r ∈ S.faces, r ⊆ t.1 :=
    fun r hr => ((mem_restrict_convexHull_faces_iff M htM).mp hr).2
  have heB : e.1 ∈ (boundaryComplex 3 S).faces := by
    dsimp only [S]
    rw [restrict_convexHull_eq_simplexComplex M htM,
      boundaryComplex_simplexComplex (M.indep htM) t.2.2]
    refine ⟨het, K.nonempty_of_mem_faces e.2.1, ?_⟩
    intro heq
    have hc := congrArg Finset.card heq
    rw [e.2.2.1, t.2.2] at hc
    omega
  let G := @upperLink E3 _ _ (Classical.decEq E3) (dualCell S e.1 heS)
    {e.1.centroid ℝ id}
  have hGS : G.faces ⊆ (@secondDerived E3 _ _ (Classical.decEq E3) S).faces :=
    (@upperLink_faces_subset E3 _ _ (Classical.decEq E3) _ _).trans
      (@barycentricSubdivision_faces_subset E3 _ _ (Classical.decEq E3) _ _
        (dualCell_faces_subset S heS))
  have hGMc := hGS.trans
    (@secondDerived_faces_subset E3 _ _ (Classical.decEq E3) _ _ hSM)
  have hR : @secondDerived E3 _ _ (Classical.decEq E3) M = secondDerived M :=
    congrArg (fun d : DecidableEq E3 => @secondDerived E3 _ _ d M)
      (Subsingleton.elim _ _)
  have hGM : G.faces ⊆ (secondDerived M).faces := hR ▸ hGMc
  let _ : Finite S.faces := (restrict_faces_finite M _).to_subtype
  have hSball : IsPLBall 3 S.space := by
    rw [show S.space = convexHull ℝ (t.1 : Set E3) from restrict_convexHull_space htM]
    exact isPLBall_convexHull_of_affineIndependent t.1 (M.indep htM) t.2.2
  let R := (derivedNeighborhoodCell S t.1).space ∪
    ⋃ s ∈ t.1.powersetCard 3, (derivedNeighborhoodCell S s).space
  have hRS : R ⊆ S.space := union_subset (derivedNeighborhoodCell_space_subset S t.1)
    (iUnion₂_subset fun s _ => derivedNeighborhoodCell_space_subset S s)
  have htrace : compactDualCutCell M K hKM (.edgeArc i) = G.space := by
    change compactDualResidualCell M K t.1 ∩ (splittingDisk M e.1 (hKM e.2.1)).space = _
    rw [compactDualResidualCell_eq_derived_tetrahedron M K hKM t, inter_comm]
    change (splittingDisk M e.1 (hKM e.2.1)).space ∩ R = _
    calc
      _ = ((splittingDisk M e.1 (hKM e.2.1)).space ∩ S.space) ∩ R := by
        ext x
        exact ⟨fun h => ⟨⟨h.1, hRS h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      _ = (splittingDisk S e.1 heS).space ∩ R := by
        rw [splittingDisk_space_inter_subcomplex M S hSM heS]
      _ = _ := splittingDisk_inter_tetraResidual_eq_upperLink S heS htS e.2.2.1 t.2.2 hmax
  refine ⟨G, hGM, htrace.symm, ?_⟩
  have hSman := hSball.isCombinatorialManifoldWithBoundary
  have hB : boundaryComplex 3 S = @boundaryComplex E3 _ _ (Classical.decEq E3) 3 S :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 3 S)
      (Subsingleton.elim _ _)
  exact hSman.isPLBall_upperLink_dualCell_apex_of_mem_boundaryComplex S (hB ▸ heB)
    (k := 1) e.2.2.1

open Classical in
theorem compactDualCutCell_markedPoint_eq_singleton
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (p : CompactMarkIndex K K) :
    compactDualCutCell M K hKM (.markedPoint p) =
      {({p.1.2.1.centroid ℝ id, p.1.1.1.centroid ℝ id} : Finset E3).centroid ℝ id} := by
  let s := p.1.1
  let e := p.1.2
  let S := restrict M (convexHull ℝ (s.1 : Set E3))
  have hsM : s.1 ∈ M.faces := hKM s.2.1
  have hSM : S.faces ⊆ M.faces := restrict_faces_subset _ _
  have hsS : s.1 ∈ S.faces := ⟨hsM, subset_rfl⟩
  have hes : e.1 ⊆ s.1 := face_subset_of_incident e.2.1 s.2.1 p.2
  have heS : e.1 ∈ S.faces := (mem_restrict_convexHull_faces_iff M hsM).mpr
    ⟨K.nonempty_of_mem_faces e.2.1, hes⟩
  change (splittingDisk M e.1 (hKM e.2.1)).space ∩ compactDualResidualCell M K s.1 = _
  rw [compactDualResidualCell_eq_derived_triangle M K hKM s]
  calc
    _ = ((splittingDisk M e.1 (hKM e.2.1)).space ∩ S.space) ∩
        (derivedNeighborhoodCell S s.1).space := by
      ext x
      exact ⟨fun h => ⟨⟨h.1, derivedNeighborhoodCell_space_subset S s.1 h.2⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    _ = (splittingDisk S e.1 heS).space ∩ (derivedNeighborhoodCell S s.1).space := by
      rw [splittingDisk_space_inter_subcomplex M S hSM heS]
    _ = _ := by
      have h := splittingDisk_inter_derivedNeighborhoodCell_eq_singleton S heS hsS hes
        (by rw [s.2.2, e.2.2.1])
        (fun r hr => ((mem_restrict_convexHull_faces_iff M hsM).mp hr).2)
      exact h.trans (congrArg (fun d : DecidableEq E3 =>
        letI : DecidableEq E3 := d
        ({({e.1.centroid ℝ id, s.1.centroid ℝ id} : Finset E3).centroid ℝ id} : Set E3))
        (Subsingleton.elim _ _))

open Classical in
theorem isPLCellOn_compactDualFaceArc
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (a : CompactArcIndex K K) :
    IsPLCellOn 1 (compactDualCutCell M K hKM (.faceArc a))
      (compactDualCutBoundary M K hKM (.faceArc a)) := by
  obtain ⟨G, hGM, hG, hball⟩ := exists_subcomplex_compactDualFaceArc M K hKM a
  apply isPLCellOn_of_isPLBall_restrict_space (secondDerived M) (hG ▸ hball)
  rw [← hG, restrict_eq_of_subcomplex _ _ hGM]

open Classical in
theorem isPLCellOn_compactDualEdgeArc
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (i : CompactEdgeArcIndex K K) :
    IsPLCellOn 1 (compactDualCutCell M K hKM (.edgeArc i))
      (compactDualCutBoundary M K hKM (.edgeArc i)) := by
  obtain ⟨G, hGM, hG, hball⟩ := exists_subcomplex_compactDualEdgeArc M K hKM i
  apply isPLCellOn_of_isPLBall_restrict_space (secondDerived M) (hG ▸ hball)
  rw [← hG, restrict_eq_of_subcomplex _ _ hGM]

open Classical in
theorem isPLCellOn_compactDualMarkedPoint
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (p : CompactMarkIndex K K) :
    IsPLCellOn 0 (compactDualCutCell M K hKM (.markedPoint p))
      (compactDualCutBoundary M K hKM (.markedPoint p)) := by
  have hP := compactDualCutCell_markedPoint_eq_singleton M K hKM p
  have hball : IsPLBall 0 (compactDualCutCell M K hKM (.markedPoint p)) := by
    rw [hP]
    exact isPLBall_zero_singleton _
  exact isPLCellOn_of_isPLBall_restrict_space (secondDerived M) hball
    (restrict_compactDualCutCell_space M K hKM (.markedPoint p))

end DifferentialGeometry.Topology.PiecewiseLinear

end CompactDualTraces
