module

public import DifferentialGeometry.Topology.PiecewiseLinear.GraphArcSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphPatches
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphResidualSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphSplitBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryComplementCover
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCellSeparation

@[expose] public section

section GraphArcBoundaries

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem LocallyFinitePLPieceIn.isPLCellOn_image_of_isPLHomeomorphOn_Icc
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} (T : LocallyFinitePLPieceIn E 3 M U) {P : Set E} {γ : ℝ → E}
    (hsub : P ⊆ T.complex.space) (hγ : IsPLHomeomorphOn γ (Icc 0 1) P) :
    IsPLCellOn 1 (T.map '' P) {T.map (γ 0), T.map (γ 1)} := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  have hbij : BijOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (Icc 0 1) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun t ht => ?_⟩
    · have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
      exact ⟨hx.1 1, by change x 1 ≤ 1; linarith [hx.1 0]⟩
    · have hsumx : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
      have hsumy : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
      change x 1 = y 1 at hxy
      funext i
      fin_cases i
      · change x 0 = y 0
        linarith
      · exact hxy
    · refine ⟨![1 - t, t], ⟨?_, ?_⟩, rfl⟩
      · intro i
        fin_cases i
        · change 0 ≤ 1 - t
          linarith [ht.2]
        · exact ht.1
      · simp [Fin.sum_univ_two]
  have hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (Icc 0 1) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn (isHPolytope_stdSimplex (Fin 2)).isPolyhedron
      ((isPiecewiseAffineOn_of_affine f.toAffineMap isOpen_univ).mono_of_isPolyhedron
        (isHPolytope_stdSimplex (Fin 2)).isPolyhedron (subset_univ _)) hbij
  have hball : IsPLBall 1 P := ⟨γ ∘ f, hf.trans hγ⟩
  obtain ⟨L, hfin, hLP⟩ := hball.isPolyhedron.exists_simplicialComplex
  have hcell := T.isPLCellOn_image_stdSimplexBoundary L hfin (hLP.symm ▸ hsub)
    (by omega) (hLP.symm ▸ hf.trans hγ)
  simpa [hLP, stdSimplexBoundary_one_eq_pair, image_pair, f] using hcell

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

open Classical in
theorem isPLCellOn_graphFaceArc_with_marked_boundary
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (s : SimplexIndex 𝒦 3) (w : VertexIndex 𝒦 𝒦')
    (hws : Incident w.1 s.1) :
    IsPLCellOn 1 (graphVertexCell 𝒦 𝒦' w ∩
      graphResidualCell 𝒦 𝒦' s.1)
      (⋃ (e : EdgeIndex 𝒦 𝒦') (_ : Incident e.1 s.1) (_ : w.1 ⊆ e.1),
        graphSplitCell 𝒦 𝒦' e ∩ graphResidualCell 𝒦 𝒦' s.1) := by
  classical
  let S₀ := simplexComplex s.1 (𝒦.complex.indep s.2.1)
  let B₀ := simplexBoundary s.1 (𝒦.complex.indep s.2.1)
  let S := restrict 𝒦'.complex (convexHull ℝ (s.1 : Set Ea))
  let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
  let L₀ := restrict 𝒦.complex (𝒦.map ⁻¹' graphSkeletonSpace 𝒦)
  have hS₀space : S₀.space = convexHull ℝ (s.1 : Set Ea) :=
    simplexComplex_space _ _ (𝒦.complex.nonempty_of_mem_faces s.2.1)
  have hS₀K : S₀.faces ⊆ 𝒦.complex.faces :=
    fun _ ht => 𝒦.complex.down_closed s.2.1 ht.2 ht.1
  have hSsub : IsSubdivision S S₀ := by
    simpa only [hS₀space] using hsub.restrict S₀ hS₀K
  have hSspace : S.space = convexHull ℝ (s.1 : Set Ea) := hSsub.space_eq.trans hS₀space
  have hS₀ : IsPLBall 2 S₀.space := hS₀space.symm ▸
    isPLBall_convexHull_of_affineIndependent s.1 (𝒦.complex.indep s.2.1) s.2.2
  have hS : IsPLBall 2 S.space := hSsub.space_eq.symm ▸ hS₀
  let _ : Finite S₀.faces := (simplexComplex_faces_finite _ _).to_subtype
  let _ : Finite S.faces := (𝒦'.restrict_faces_finite_of_isCompact
    (s.1.finite_toSet.isCompact_convexHull ℝ)
      ((𝒦.complex.convexHull_subset_space s.2.1).trans hsub.space_eq.symm.subset)).to_subtype
  have hSbd : (boundaryComplex 2 S).space = B₀.space := by
    rw [boundaryComplex_space_of_isSubdivision S₀ S hS₀.isCombinatorialManifoldWithBoundary
      hSsub, show boundaryComplex 2 S₀ = B₀ from
        boundaryComplex_simplexComplex (𝒦.complex.indep s.2.1) s.2.2]
  have hLspace : L.space = L₀.space :=
    (isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap).space_eq
  have hcore : L.space ∩ S.space = (boundaryComplex 2 S).space := by
    rw [hSbd, hLspace, hSspace, ← hS₀space,
      ← restrict_space_eq_inter_of_faces_subset 𝒦.complex L₀ S₀
        (restrict_faces_subset _ _) hS₀K, hS₀space,
      restrict_graph_core_triangle_eq_simplexBoundary 𝒦 s]
  have hLS : restrict L S.space = boundaryComplex 2 S :=
    eq_of_faces_subset_of_space_eq _ _ S
      (fun _ hu => ((mem_restrict_faces_iff_of_faces_subset 𝒦'.complex L S
        (restrict_faces_subset _ _) (restrict_faces_subset _ _)).mp hu).2)
      (boundaryComplex_faces_subset 2 S)
      ((restrict_space_eq_inter_of_faces_subset 𝒦'.complex L S
        (restrict_faces_subset _ _) (restrict_faces_subset _ _)).trans hcore)
  let v := w.1.centroid ℝ id
  have hvS : {v} ∈ S.faces := by
    rw [show ({v} : Finset Ea) = w.1 from (vertexIndex_eq_singleton_centroid w).symm]
    exact ⟨w.2.1, convexHull_min hws (convex_convexHull ℝ (s.1 : Set Ea))⟩
  have hvL : {v} ∈ L.faces := singleton_centroid_mem_graphCore w
  have hvB : {v} ∈ (boundaryComplex 2 S).faces := by
    rw [← hLS]
    exact ⟨hvL, hSspace.symm ▸ hvS.2⟩
  have hres : closure (convexHull ℝ (s.1 : Set Ea) \
      (derivedNeighborhood 𝒦'.complex L).space) =
      closure (S.space \
        (derivedNeighborhood S (boundaryComplex 2 S)).space) := by
    congr 1
    rw [← hLS, derivedNeighborhood_restrict_core_eq 𝒦'.complex S L
      (restrict_faces_subset _ _) (restrict_faces_subset _ _),
      ← derivedNeighborhood_space_inter_subcomplex 𝒦'.complex S L (restrict_faces_subset _ _),
      hSspace]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  let C := closure (convexHull ℝ (s.1 : Set Ea) \
    (derivedNeighborhood 𝒦'.complex L).space)
  have hCS : C ⊆ S.space := hSspace.symm ▸
    closure_minimal sdiff_subset (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hCK : C ⊆ 𝒦'.complex.space :=
    hCS.trans (space_mono_of_faces_subset (restrict_faces_subset _ _))
  have htrace : (graphDualCell 𝒦'.complex L v).space ∩ C =
      (graphDualCell S (boundaryComplex 2 S) v).space ∩
        closure (S.space \ (derivedNeighborhood S (boundaryComplex 2 S)).space) := by
    rw [← inter_eq_right.mpr hCS, ← inter_assoc,
      graphDualCell_space_inter_subcomplex 𝒦'.complex S L (restrict_faces_subset _ _) hvS,
      ← graphDualCell_restrict_core_eq 𝒦'.complex S L
        (restrict_faces_subset _ _) (restrict_faces_subset _ _), hLS]
    exact congrArg (fun A => (graphDualCell S (boundaryComplex 2 S) v).space ∩ A) hres
  obtain ⟨γ, hγ, hpoints⟩ := exists_isPLHomeomorphOn_graphDualCell_inter_boundary_residual S hS hvB
  have hGsub : (graphDualCell 𝒦'.complex L v).space ⊆ 𝒦'.complex.space :=
    (graphDualCell_space_subset _ _ _).trans (derivedNeighborhood_space_subset _ _)
  have hcell := 𝒦'.isPLCellOn_image_of_isPLHomeomorphOn_Icc
    (inter_subset_left.trans hGsub) (htrace.symm ▸ hγ)
  rw [𝒦'.bijOn.injOn.image_inter hGsub hCK,
    image_closure_sdiff_derivedNeighborhood_eq_graphResidualCell hsub hmap s.2.1] at hcell
  have hmark (e : EdgeIndex 𝒦 𝒦') (heS : e.1 ∈ S.faces) :
      𝒦'.map '' ((splittingDisk S e.1 heS).space ∩
        closure (S.space \ (derivedNeighborhood S (boundaryComplex 2 S)).space)) =
      graphSplitCell 𝒦 𝒦' e ∩ graphResidualCell 𝒦 𝒦' s.1 := by
    rw [← image_closure_sdiff_derivedNeighborhood_eq_graphResidualCell
      hsub hmap s.2.1]
    change _ = 𝒦'.map '' (splittingDisk 𝒦'.complex e.1 e.2.1).space ∩ 𝒦'.map '' C
    rw [← 𝒦'.bijOn.injOn.image_inter (splittingDisk_space_subset _ e.2.1) hCK]
    congr 1
    rw [← inter_eq_right.mpr hCS, ← inter_assoc,
      splittingDisk_space_inter_subcomplex 𝒦'.complex S (restrict_faces_subset _ _) heS]
    exact congrArg (fun A => (splittingDisk S e.1 heS).space ∩ A) hres.symm
  have hbd : {𝒦'.map (γ 0), 𝒦'.map (γ 1)} =
      ⋃ (e : EdgeIndex 𝒦 𝒦') (_ : Incident e.1 s.1) (_ : w.1 ⊆ e.1),
        graphSplitCell 𝒦 𝒦' e ∩ graphResidualCell 𝒦 𝒦' s.1 := by
    rw [← image_pair, hpoints, image_iUnion]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨d, hxd⟩ := mem_iUnion.mp hx
      have hdG : d.1 ∈ (restrict L S.space).faces := by
        rw [hLS]
        exact d.2.1
      have hdL : d.1 ∈ L.faces := hdG.1
      have hdS : d.1 ∈ S.faces := boundaryComplex_faces_subset 2 S d.2.1
      let e : EdgeIndex 𝒦 𝒦' := ⟨d.1, hdL.1, d.2.2.1, by
        rintro _ ⟨y, hy, rfl⟩
        exact hdL.2 hy⟩
      have hes : Incident e.1 s.1 := fun y hy =>
        hdS.2 (subset_convexHull ℝ _ hy)
      have hwe : w.1 ⊆ e.1 := by
        rw [vertexIndex_eq_singleton_centroid w]
        exact Finset.singleton_subset_iff.mpr d.2.2.2
      exact mem_iUnion₂.mpr ⟨e, hes, mem_iUnion.mpr ⟨hwe, (hmark e hdS).subset hxd⟩⟩
    · intro x hx
      obtain ⟨e, hes, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨hwe, hxe⟩ := mem_iUnion.mp hx
      have heS : e.1 ∈ S.faces := ⟨e.2.1,
        convexHull_min hes (convex_convexHull ℝ (s.1 : Set Ea))⟩
      have heL : e.1 ∈ L.faces := ⟨e.2.1, fun y hy => e.2.2.2 (mem_image_of_mem _ hy)⟩
      have heB : e.1 ∈ (boundaryComplex 2 S).faces := hLS ▸
        (show e.1 ∈ (restrict L S.space).faces from ⟨heL, hSspace.symm ▸ heS.2⟩)
      have hve : v ∈ e.1 := hwe (by rw [vertexIndex_eq_singleton_centroid w]; simp [v])
      exact mem_iUnion.mpr ⟨⟨e.1, heB, e.2.2.1, hve⟩, (hmark e heS).symm.subset hxe⟩
  exact hbd ▸ hcell

theorem isPLCellOn_graphFaceArc_proper_faces
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK : IsCombinatorialManifold 3 𝒦'.complex) (a : ArcIndex 𝒦 𝒦') :
    IsPLCellOn 1 (graphCutFamily 𝒦 𝒦' (.faceArc a))
      (⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.faceArc a) \ {.faceArc a},
        graphCutFamily 𝒦 𝒦' m) := by
  classical
  have hA := isPLCellOn_graphFaceArc_with_marked_boundary hsub hmap a.1.1 a.1.2 a.2
  suffices (⋃ (e : EdgeIndex 𝒦 𝒦') (_ : Incident e.1 a.1.1.1)
      (_ : a.1.2.1 ⊆ e.1), graphSplitCell 𝒦 𝒦' e ∩
        graphResidualCell 𝒦 𝒦' a.1.1.1) =
      ⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.faceArc a) \ {.faceArc a},
        graphCutFamily 𝒦 𝒦' m by
    rw [← this]
    exact hA
  apply Subset.antisymm
  · intro x hx
    obtain ⟨e, hes, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hwe, hxe⟩ := mem_iUnion.mp hx
    let p : MarkIndex 𝒦 𝒦' := ⟨(a.1.1, e), hes⟩
    refine mem_iUnion₂.mpr ⟨.markedPoint p, ⟨?_, by simp⟩, hxe⟩
    exact fun y hy => ⟨graphSplitCell_subset_vertex_of_subset hsub hmap
      a.1.2 e hwe hy.1, hy.2⟩
  · refine iUnion₂_subset fun l hl => ?_
    have hLA : graphCutFamily 𝒦 𝒦' l ⊆
        graphCutFamily 𝒦 𝒦' (.faceArc a) := hl.1
    have hne : l ≠ .faceArc a := hl.2
    cases l with
    | vertexBall w =>
        have hd := (isPLCellOn_graphVertexCell hsub hmap
          hK.isCombinatorialManifoldWithBoundary w).dim_le_of_subset hA hLA
        omega
    | tetraBall t =>
        cases graphCutFamily_subset_strict_on_tetrahedra hsub hmap t (.faceArc a) hLA
    | splitDisk e =>
        have hd := (isPLCellOn_graphSplitCell hK e).dim_le_of_subset hA hLA
        omega
    | faceDisk s =>
        obtain ⟨B, hB⟩ := exists_isPLCellOn_graphResidualTriangle hsub hmap s
        have hd := hB.dim_le_of_subset hA hLA
        omega
    | patch p =>
        rcases graphCutFamily_subset_strict_on_patches hsub hmap p (.faceArc a) hLA
          with heq | hdim
        · cases heq
        · simp only [dim] at hdim
          omega
    | faceArc b =>
        rcases (graphCutFamily_subset_strict_on_arcs hsub hmap).1 b (.faceArc a) hLA
          with heq | hdim
        · exact (hne heq).elim
        · simp only [dim] at hdim
          omega
    | edgeArc i =>
        rcases (graphCutFamily_subset_strict_on_arcs hsub hmap).2 i (.faceArc a) hLA
          with heq | hdim
        · cases heq
        · simp only [dim] at hdim
          omega
    | markedPoint p =>
        intro x hx
        have hxA := hLA hx
        have hs : p.1.1 = a.1.1 := by
          by_contra hs
          exact disjoint_left.mp (pairwiseDisjoint_graphResidualTriangle hsub hmap hs)
            hx.2 hxA.2
        have hwe := vertex_subset_edge_of_graphVertexCell_inter_splitCell_nonempty
          hsub hmap a.1.2 p.1.2 ⟨x, hxA.1, hx.1⟩
        have hes : Incident p.1.2.1 a.1.1.1 := hs ▸ p.2
        exact mem_iUnion₂.mpr ⟨p.1.2, hes, mem_iUnion.mpr ⟨hwe, hx.1, hxA.2⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end GraphArcBoundaries

section GraphEdgeBoundaries

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem boundary_restrict_circle_subset_simplexBoundary
    (K R J : Geometry.SimplicialComplex ℝ E) [Finite J.faces]
    (hsub : IsSubdivision R K) (hJR : J.faces ⊆ R.faces) (hJ : IsPLSphere 1 J.space)
    {t : Finset E} (ht : t ∈ K.faces) (hmax : ∀ u ∈ K.faces, t ⊆ u → u = t)
    (hA : IsPLBall 1 (restrict J (convexHull ℝ (t : Set E))).space) :
    (boundaryComplex 1 (restrict J (convexHull ℝ (t : Set E)))).space ⊆
      (simplexBoundary t (K.indep ht)).space := by
  classical
  let A := restrict J (convexHull ℝ (t : Set E))
  let _ : Finite A.faces := ((Set.toFinite J.faces).subset (restrict_faces_subset _ _)).to_subtype
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (boundaryComplex 1 A).mem_space_iff.mp hx
  obtain ⟨u, hu, hsu, hucard, _⟩ := hs.2
  have hscard : s.card = 1 := by
    have hle := (Finset.card_le_card hsu).trans hucard
    have hpos := Finset.card_pos.mpr (A.nonempty_of_mem_faces hs.1)
    omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hscard
  have hxv : x = v := by simpa only [Finset.coe_singleton, convexHull_singleton,
    mem_singleton_iff] using hxs
  subst x
  by_contra hvB
  have hvT : v ∈ convexHull ℝ (t : Set E) := hs.1.2 (by simp)
  have hvopen : v ∈ Analysis.Convex.openSimplex t := by
    rw [openSimplex_eq_sdiff_simplexBoundary t (K.indep ht)]
    exact ⟨hvT, hvB⟩
  have hface : ∀ q ∈ J.faces, v ∈ q → q ∈ A.faces := by
    intro q hq hvq
    obtain ⟨p, hp, hqp⟩ := hsub.exists_face_subset (hJR hq)
    have hvp := hqp (subset_convexHull ℝ (q : Set E) hvq)
    have htp : t ⊆ p := face_subset_of_mem_openSimplex_of_mem_convexHull K ht hp hvopen hvp
    exact ⟨hq, (hmax p hp htp) ▸ hqp⟩
  obtain ⟨a, ha⟩ := (hA.isCombinatorialManifoldWithBoundary.mem_boundaryComplex_iff_unique_coface
    A (Finset.card_singleton v)).mp hs
  obtain ⟨b, c, hbc, hco⟩ := hJ.isCombinatorialManifold.codimension_one_cofaces J hs.1.1
    (Finset.card_singleton v)
  have hba : b = a := by
    have hb : b ∉ ({v} : Finset E) ∧ insert b {v} ∈ J.faces := by
      change b ∈ {z | z ∉ ({v} : Finset E) ∧ insert z {v} ∈ J.faces}
      rw [hco]
      exact mem_insert _ _
    have hbA : b ∈ {z | z ∉ ({v} : Finset E) ∧ insert z {v} ∈ A.faces} :=
      ⟨hb.1, hface _ hb.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    simpa only [ha, mem_singleton_iff] using hbA
  have hca : c = a := by
    have hc : c ∉ ({v} : Finset E) ∧ insert c {v} ∈ J.faces := by
      change c ∈ {z | z ∉ ({v} : Finset E) ∧ insert z {v} ∈ J.faces}
      rw [hco]
      exact mem_insert_of_mem _ (mem_singleton _)
    have hcA : c ∈ {z | z ∉ ({v} : Finset E) ∧ insert z {v} ∈ A.faces} :=
      ⟨hc.1, hface _ hc.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    simpa only [ha, mem_singleton_iff] using hcA
  exact hbc (hba.trans hca.symm)

open Classical in
private theorem isPLSphere_splittingDisk_inter_residual_inter_boundary
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : L.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ L.faces) (heB : e ∈ (boundaryComplex 3 K).faces)
    (hcard : e.card = 2) (hmax : ∀ s ∈ L.faces, s.card ≤ e.card) :
    IsPLSphere 0 (((splittingDisk K e (hL he)).space ∩
      closure (K.space \ (derivedNeighborhood K L).space)) ∩ (boundaryComplex 3 K).space) := by
  classical
  let D := splittingDisk K e (hL he)
  let R := closure (K.space \ (derivedNeighborhood K L).space)
  let T := D.space ∩ R
  let B := boundaryComplex 3 K
  let G := restrict L B.space
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  let _ : Finite (dualCell K e (hL he)).faces := (dualCell_faces_finite K (hL he)).to_subtype
  have hBS : B.faces ⊆ K.faces := boundaryComplex_faces_subset 3 K
  have hGB : G.faces ⊆ B.faces := fun f hf =>
    ((mem_restrict_faces_iff_of_faces_subset K L B hL hBS).mp hf).2
  have heG : e ∈ G.faces := ⟨he, B.convexHull_subset_space heB⟩
  have hmaxG : ∀ f ∈ G.faces, f.card ≤ e.card := fun f hf => hmax f hf.1
  have hlocal : B.space \ (derivedNeighborhood K L).space =
      B.space \ (derivedNeighborhood B G).space := by
    rw [show G = restrict L B.space from rfl,
      derivedNeighborhood_restrict_core_eq K B L hBS hL,
      ← derivedNeighborhood_space_inter_subcomplex K B L hBS]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have htrace : T ∩ B.space = (splittingDisk B e heB).space ∩
      closure (B.space \ (derivedNeighborhood B G).space) := by
    change (D.space ∩ R) ∩ B.space = _
    rw [show (D.space ∩ R) ∩ B.space = (D.space ∩ B.space) ∩ (R ∩ B.space) by
      ext x; simp only [mem_inter_iff]; tauto]
    rw [show D.space ∩ B.space = (splittingDisk B e heB).space from
      splittingDisk_space_inter_subcomplex K B hBS heB,
      show R ∩ B.space = closure (B.space \ (derivedNeighborhood K L).space) from
        closure_sdiff_derivedNeighborhood_inter_subcomplex_ambient K K B L (subset_refl _) hBS hL,
      hlocal]
  change IsPLSphere 0 (T ∩ B.space)
  rw [htrace]
  rw [splittingDisk_inter_residual_eq_geometricLink B G hGB heG hmaxG]
  let _ : Finite (dualCell B e heB).faces := (dualCell_faces_finite B heB).to_subtype
  rw [isPLSphere_geometricLink_iff_of_isSubdivision
    (barycentricSubdivision_isSubdivision (dualCell B e heB))
    (singleton_centroid_mem_dualCell B heB), geometricLink_dualCell]
  exact (isCombinatorialManifold_boundaryComplex K hK).isPLSphere_upperLink B heB
    (k := 1) hcard (by omega)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

open Classical in
theorem isPLCellOn_graphEdgeArc_with_rim_boundary
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex)
    (t : SimplexIndex 𝒦 4) (e : EdgeIndex 𝒦 𝒦')
    (het : Incident e.1 t.1) :
    IsPLCellOn 1 (graphSplitCell 𝒦 𝒦' e ∩
      graphResidualCell 𝒦 𝒦' t.1)
      ((graphSplitCell 𝒦 𝒦' e ∩ graphResidualCell 𝒦 𝒦' t.1) ∩
        simplexRim 𝒦 t.1) := by
  classical
  let S₀ := simplexComplex t.1 (𝒦.complex.indep t.2.1)
  let B₀ := simplexBoundary t.1 (𝒦.complex.indep t.2.1)
  let S := restrict 𝒦'.complex (convexHull ℝ (t.1 : Set Ea))
  let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
  let L₀ := restrict 𝒦.complex (𝒦.map ⁻¹' graphSkeletonSpace 𝒦)
  let G := restrict L S.space
  have hS₀space : S₀.space = convexHull ℝ (t.1 : Set Ea) :=
    simplexComplex_space _ _ (𝒦.complex.nonempty_of_mem_faces t.2.1)
  have hS₀K : S₀.faces ⊆ 𝒦.complex.faces :=
    fun _ ht => 𝒦.complex.down_closed t.2.1 ht.2 ht.1
  have hSsub : IsSubdivision S S₀ := by
    simpa only [hS₀space] using hsub.restrict S₀ hS₀K
  have hSspace : S.space = convexHull ℝ (t.1 : Set Ea) := hSsub.space_eq.trans hS₀space
  have hS₀ : IsPLBall 3 S₀.space := hS₀space.symm ▸
    isPLBall_convexHull_of_affineIndependent t.1 (𝒦.complex.indep t.2.1) t.2.2
  have hS : IsPLBall 3 S.space := hSsub.space_eq.symm ▸ hS₀
  let _ : Finite S₀.faces := (simplexComplex_faces_finite _ _).to_subtype
  let _ : Finite S.faces := (𝒦'.restrict_faces_finite_of_isCompact
    (t.1.finite_toSet.isCompact_convexHull ℝ)
      ((𝒦.complex.convexHull_subset_space t.2.1).trans hsub.space_eq.symm.subset)).to_subtype
  have hSbd : (boundaryComplex 3 S).space = B₀.space := by
    rw [boundaryComplex_space_of_isSubdivision S₀ S hS₀.isCombinatorialManifoldWithBoundary
      hSsub, show boundaryComplex 3 S₀ = B₀ from
        boundaryComplex_simplexComplex (𝒦.complex.indep t.2.1) t.2.2]
  have hcore := isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap
  have hGS : G.faces ⊆ S.faces := fun f hf =>
    ((mem_restrict_faces_iff_of_faces_subset 𝒦'.complex L S
      (restrict_faces_subset _ _) (restrict_faces_subset _ _)).mp hf).2
  have heS : e.1 ∈ S.faces := ⟨e.2.1,
    convexHull_min het (convex_convexHull ℝ (t.1 : Set Ea))⟩
  have heL : e.1 ∈ L.faces := ⟨e.2.1, fun x hx => e.2.2.2 (mem_image_of_mem _ hx)⟩
  have heG : e.1 ∈ G.faces := ⟨heL, hSspace.symm ▸ heS.2⟩
  have heB : e.1 ∈ (boundaryComplex 3 S).faces := by
    have hcen : e.1.centroid ℝ id ∈ convexHull ℝ (e.1 : Set Ea) :=
      e.1.centroid_mem_convexHull (𝒦'.complex.nonempty_of_mem_faces e.2.1)
    have hxL : e.1.centroid ℝ id ∈ L₀.space := hcore.space_eq ▸
      L.convexHull_subset_space heL hcen
    obtain ⟨f, hf, hxf⟩ := L₀.mem_space_iff.mp hxL
    obtain ⟨hfK, hfcard⟩ := (mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp hf
    have hxft : e.1.centroid ℝ id ∈ convexHull ℝ ((f ∩ t.1 : Finset Ea) : Set Ea) := by
      rw [Finset.coe_inter, ← 𝒦.complex.convexHull_inter_convexHull hfK t.2.1]
      exact ⟨hxf, heS.2 hcen⟩
    have hfne : (f ∩ t.1).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hxft
      simp only [Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hxft
    have hfB : f ∩ t.1 ∈ B₀.faces := by
      refine ⟨Finset.inter_subset_right, hfne, ?_⟩
      intro heq
      have hle := Finset.card_le_card (Finset.inter_subset_left : f ∩ t.1 ⊆ f)
      rw [heq, t.2.2] at hle
      omega
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 S) heS
      (centroid_mem_openSimplex (𝒦'.complex.nonempty_of_mem_faces e.2.1))
    rw [hSbd]
    exact B₀.convexHull_subset_space hfB hxft
  have hmax : ∀ f ∈ G.faces, f.card ≤ e.1.card := by
    intro f hf
    rw [e.2.2.1]
    exact hcore.card_le
      (fun q hq => ((mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp hq).2) hf.1
  have hball := hS.isCombinatorialManifoldWithBoundary.isPLBall_splittingDisk_inter_residual
    S G hGS heG heB (k := 1) e.2.2.1 hmax
  have hres : closure (convexHull ℝ (t.1 : Set Ea) \
      (derivedNeighborhood 𝒦'.complex L).space) =
      closure (S.space \ (derivedNeighborhood S G).space) := by
    congr 1
    rw [show G = restrict L S.space from rfl,
      derivedNeighborhood_restrict_core_eq 𝒦'.complex S L
        (restrict_faces_subset _ _) (restrict_faces_subset _ _),
      ← derivedNeighborhood_space_inter_subcomplex 𝒦'.complex S L (restrict_faces_subset _ _),
      hSspace]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  let C := closure (convexHull ℝ (t.1 : Set Ea) \
    (derivedNeighborhood 𝒦'.complex L).space)
  have hCS : C ⊆ S.space := hSspace.symm ▸
    closure_minimal sdiff_subset (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hCK : C ⊆ 𝒦'.complex.space :=
    hCS.trans (space_mono_of_faces_subset (restrict_faces_subset _ _))
  have hraw : IsPLBall 1 ((splittingDisk 𝒦'.complex e.1 e.2.1).space ∩ C) := by
    rw [← inter_eq_right.mpr hCS, ← inter_assoc,
      splittingDisk_space_inter_subcomplex 𝒦'.complex S (restrict_faces_subset _ _) heS]
    simpa only [C, hres] using hball
  let J := boundaryComplex 2 (splittingDisk 𝒦'.complex e.1 e.2.1)
  let A := restrict J (convexHull ℝ (t.1 : Set Ea))
  have hDfin := 𝒦'.splittingDisk_faces_finite ⟨e.1, e.2.1, e.2.2.1⟩
  let _ : Finite (splittingDisk 𝒦'.complex e.1 e.2.1).faces := hDfin.to_subtype
  let _ : Finite J.faces := (boundaryComplex_faces_finite 2 _).to_subtype
  have hAfin : A.faces.Finite := (Set.toFinite J.faces).subset (restrict_faces_subset _ _)
  let _ : Finite A.faces := hAfin.to_subtype
  have hJ : IsPLSphere 1 J.space := isPLSphere_boundaryComplex_space_of_isPLBall _
    (𝒦'.isPLBall_splittingDisk hK' e.2.1 (k := 1) e.2.2.1 (by omega))
  have hJR : J.faces ⊆ (secondDerived 𝒦'.complex).faces := fun q hq =>
    splittingDisk_faces_subset _ e.2.1 (boundaryComplex_faces_subset 2 _ hq)
  have hJspace : J.space ⊆ 𝒦'.complex.space :=
    (space_mono_of_faces_subset hJR).trans (secondDerived_isSubdivision _).space_eq.subset
  have hAs : A.space = J.space ∩ convexHull ℝ (t.1 : Set Ea) := by
    change (restrict J (convexHull ℝ (t.1 : Set Ea))).space = _
    rw [← hSspace, ← (secondDerived_isSubdivision S).space_eq]
    exact restrict_space_eq_inter_of_faces_subset (secondDerived 𝒦'.complex) J
      (secondDerived S) hJR (secondDerived_faces_subset (restrict_faces_subset _ _))
  have hAraw : A.space = (splittingDisk 𝒦'.complex e.1 e.2.1).space ∩ C := by
    rw [hAs, show J = boundaryComplex 2 (splittingDisk 𝒦'.complex e.1 e.2.1) from rfl,
      𝒦'.boundaryComplex_splittingDisk_eq_geometricLink hK' ⟨e.1, e.2.1, e.2.2.1⟩]
    have hm : ∀ f ∈ L.faces, f.card ≤ e.1.card := by
      intro f hf
      rw [e.2.2.1]
      exact hcore.card_le
        (fun q hq => ((mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp hq).2) hf
    simpa only [C, hSspace] using
      (splittingDisk_inter_subcomplex_residual_eq_geometricLink 𝒦'.complex S L
        (restrict_faces_subset _ _) (restrict_faces_subset _ _) heL hm).symm
  have hA : IsPLBall 1 A.space := hAraw.symm ▸ hraw
  have hlocal : A.space = (splittingDisk S e.1 heS).space ∩
      closure (S.space \ (derivedNeighborhood S G).space) := by
    rw [hAraw, ← inter_eq_right.mpr hCS, ← inter_assoc,
      splittingDisk_space_inter_subcomplex 𝒦'.complex S (restrict_faces_subset _ _) heS,
      show C = closure (S.space \ (derivedNeighborhood S G).space) from hres]
  have hzero : IsPLSphere 0 (A.space ∩ B₀.space) := by
    rw [hlocal, ← hSbd]
    exact isPLSphere_splittingDisk_inter_residual_inter_boundary S G
      hS.isCombinatorialManifoldWithBoundary hGS heG heB e.2.2.1 hmax
  have hmaxT : ∀ q ∈ 𝒦.complex.faces, t.1 ⊆ q → q = t.1 := by
    intro q hq htq
    obtain ⟨r, _, hqr, hrcard⟩ := 𝒦.exists_face_superset_card_eq hK hq
    apply (Finset.eq_of_subset_of_card_le htq _).symm
    have hle := Finset.card_le_card hqr
    rw [t.2.2]
    omega
  have hbdsub : (boundaryComplex 1 A).space ⊆ A.space ∩ B₀.space :=
    subset_inter (boundaryComplex_space_subset 1 A)
      (boundary_restrict_circle_subset_simplexBoundary 𝒦.complex (secondDerived 𝒦'.complex)
        J ((secondDerived_isSubdivision _).trans hsub) hJR hJ t.2.1
        hmaxT hA)
  have hbd : (boundaryComplex 1 A).space = A.space ∩ B₀.space := by
    obtain ⟨a, b, hab, hpair⟩ := isPLSphere_zero_iff.mp
      (isPLSphere_boundaryComplex_space_of_isPLBall A hA)
    obtain ⟨c, d, hcd, hpair'⟩ := isPLSphere_zero_iff.mp hzero
    rw [hpair, hpair'] at hbdsub ⊢
    apply Set.eq_of_subset_of_ncard_le hbdsub
    rw [ncard_pair hab, ncard_pair hcd]
  have hAK : A.space ⊆ 𝒦'.complex.space := hAs.subset.trans (inter_subset_left.trans hJspace)
  have hB₀K : B₀.space ⊆ 𝒦'.complex.space :=
    (show B₀.space ⊆ convexHull ℝ (t.1 : Set Ea) from fun x hx => by
      obtain ⟨q, hq, hxq⟩ := B₀.mem_space_iff.mp hx
      exact convexHull_mono (Finset.coe_subset.mpr hq.1) hxq).trans
      ((𝒦.complex.convexHull_subset_space t.2.1).trans hsub.space_eq.symm.subset)
  have himage : 𝒦'.map '' A.space = graphSplitCell 𝒦 𝒦' e ∩
      graphResidualCell 𝒦 𝒦' t.1 := by
    rw [hAraw, 𝒦'.bijOn.injOn.image_inter (splittingDisk_space_subset _ e.2.1) hCK,
      image_closure_sdiff_derivedNeighborhood_eq_graphResidualCell hsub hmap t.2.1]
    rfl
  have hrim : 𝒦'.map '' B₀.space = simplexRim 𝒦 t.1 := by
    rw [hmap]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, hq, hxq⟩ := B₀.mem_space_iff.mp hx
      exact mem_iUnion₂.mpr ⟨q, Finset.ssubset_iff_subset_ne.mpr ⟨hq.1, hq.2.2⟩,
        x, hxq, rfl⟩
    · intro x hx
      obtain ⟨q, hq, y, hy, rfl⟩ := mem_iUnion₂.mp hx
      have hqne : q.Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hy
        simp only [Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hy
      exact ⟨y, B₀.convexHull_subset_space ⟨hq.subset, hqne, hq.ne⟩ hy, rfl⟩
  have hcell := 𝒦'.isPLCellOn_image_boundaryComplex A hAfin hAK (by omega) hA
  rwa [hbd, 𝒦'.bijOn.injOn.image_inter hAK hB₀K, himage, hrim] at hcell

open Classical in
theorem isPLCellOn_graphEdgeArc_proper_faces
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (a : EdgeArcIndex 𝒦 𝒦') :
    IsPLCellOn 1 (graphCutFamily 𝒦 𝒦' (.edgeArc a))
      (⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.edgeArc a) \ {.edgeArc a},
        graphCutFamily 𝒦 𝒦' m) := by
  classical
  have hA := isPLCellOn_graphEdgeArc_with_rim_boundary hsub hmap hK hK'
    a.1.1 a.1.2 a.2
  have hcell : IsPLCellOn 1 (graphCutFamily 𝒦 𝒦' (.edgeArc a))
      ((graphSplitCell 𝒦 𝒦' a.1.2 ∩
        graphResidualCell 𝒦 𝒦' a.1.1.1) ∩ simplexRim 𝒦 a.1.1.1) := by
    simpa only [graphCutFamily, inter_comm] using hA
  suffices ((graphSplitCell 𝒦 𝒦' a.1.2 ∩
      graphResidualCell 𝒦 𝒦' a.1.1.1) ∩ simplexRim 𝒦 a.1.1.1) =
      ⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.edgeArc a) \ {.edgeArc a},
        graphCutFamily 𝒦 𝒦' m by rw [← this]; exact hcell
  apply Subset.antisymm
  · rintro x ⟨⟨hxE, hxR⟩, hxrim⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxrim
    change q ⊂ a.1.1.1 at hq
    have hqne : q.Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.mp h, simplexBody] at hxq
    have hqK := 𝒦.complex.down_closed a.1.1.2.1 hq.subset hqne
    have hxRq : x ∈ graphResidualCell 𝒦 𝒦' q :=
      (graphResidualCell_inter_simplexBody hsub hmap hqK a.1.1.2.1
        hq.subset).subset ⟨hxR, hxq⟩
    have hqcard : q.card = 3 := by
      have hlt := Finset.card_lt_card hq
      rw [a.1.1.2.2] at hlt
      by_contra h3
      have hsmall : q.card ≤ 2 := by omega
      have hem := graphResidualCell_eq_empty_of_card_le_two hsub hmap hqK hsmall
      exact Set.notMem_empty x (hem ▸ hxRq)
    let s : SimplexIndex 𝒦 3 := ⟨q, hqK, hqcard⟩
    have hes := (graphSplitCell_inter_simplexBody_nonempty_iff
      hsub hmap a.1.2 hqK).mp ⟨x, hxE, hxq⟩
    let p : MarkIndex 𝒦 𝒦' := ⟨(s, a.1.2), hes⟩
    have hsubR : graphResidualCell 𝒦 𝒦' q ⊆
        graphResidualCell 𝒦 𝒦' a.1.1.1 :=
      graphResidualCell_mono_of_incident
        fun y hy => subset_convexHull ℝ _ (hq.subset hy)
    exact mem_iUnion₂.mpr ⟨.markedPoint p,
      ⟨fun y hy => ⟨hsubR hy.2, hy.1⟩, by simp⟩, hxE, hxRq⟩
  · refine iUnion₂_subset fun l hl => ?_
    have hLA : graphCutFamily 𝒦 𝒦' l ⊆
        graphCutFamily 𝒦 𝒦' (.edgeArc a) := hl.1
    have hne : l ≠ .edgeArc a := hl.2
    cases l with
    | vertexBall w =>
        have hd := (isPLCellOn_graphVertexCell hsub hmap
          hK'.isCombinatorialManifoldWithBoundary w).dim_le_of_subset hcell hLA
        omega
    | tetraBall t =>
        cases graphCutFamily_subset_strict_on_tetrahedra hsub hmap t (.edgeArc a) hLA
    | splitDisk e =>
        have hd := (isPLCellOn_graphSplitCell hK' e).dim_le_of_subset hcell hLA
        omega
    | faceDisk s =>
        obtain ⟨B, hB⟩ := exists_isPLCellOn_graphResidualTriangle hsub hmap s
        have hd := hB.dim_le_of_subset hcell hLA
        omega
    | patch p =>
        rcases graphCutFamily_subset_strict_on_patches hsub hmap p (.edgeArc a) hLA
          with heq | hdim
        · cases heq
        · simp only [dim] at hdim
          omega
    | faceArc b =>
        rcases (graphCutFamily_subset_strict_on_arcs hsub hmap).1 b (.edgeArc a) hLA
          with heq | hdim
        · cases heq
        · simp only [dim] at hdim
          omega
    | edgeArc i =>
        rcases (graphCutFamily_subset_strict_on_arcs hsub hmap).2 i (.edgeArc a) hLA
          with heq | hdim
        · exact (hne heq).elim
        · simp only [dim] at hdim
          omega
    | markedPoint p =>
        intro x hx
        have hxA := hLA hx
        have hxI := (graphResidualCell_inter hsub hmap
          p.1.1.2.1 a.1.1.2.1).subset ⟨hx.2, hxA.1⟩
        have hst : p.1.1.1 ⊆ a.1.1.1 := by
          by_contra hn
          have hne : p.1.1.1 ∩ a.1.1.1 ≠ p.1.1.1 :=
            fun heq => hn (heq ▸ Finset.inter_subset_right)
          have hc : (p.1.1.1 ∩ a.1.1.1).card ≤ 2 := by
            have hlt := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩)
            rw [p.1.1.2.2] at hlt
            omega
          rcases (p.1.1.1 ∩ a.1.1.1).eq_empty_or_nonempty with hem | hnon
          · simp [hem, graphResidualCell, simplexBody] at hxI
          · rw [graphResidualCell_eq_empty_of_card_le_two hsub hmap
              (𝒦.complex.down_closed p.1.1.2.1 Finset.inter_subset_left hnon) hc] at hxI
            exact hxI
        have hproper : p.1.1.1 ⊂ a.1.1.1 :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hst, fun heq => by
            have := congrArg Finset.card heq
            rw [p.1.1.2.2, a.1.1.2.2] at this
            omega⟩
        exact ⟨⟨hxA.2, hxA.1⟩, mem_iUnion₂.mpr ⟨p.1.1.1, hproper,
          graphResidualCell_subset_simplexBody p.1.1.2.1 hx.2⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end GraphEdgeBoundaries

section GraphFaceBoundary

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_residual_disk_boundary_eq_inter_derivedNeighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧ IsPLBall 2 R.space ∧
      R.space = closure (K.space \ (derivedNeighborhood K (boundaryComplex 2 K)).space) ∧
      (boundaryComplex 2 R).space =
        R.space ∩ (derivedNeighborhood K (boundaryComplex 2 K)).space := by
  classical
  let B := boundaryComplex 2 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hB : IsPLSphere 1 B.space := isPLSphere_boundaryComplex_space_of_isPLBall K hK
  obtain ⟨ρ, hρ⟩ := exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle K B
    hK.isCombinatorialManifoldWithBoundary (boundaryComplex_faces_subset 2 K)
    hB.isCombinatorialManifold hB.isConnected (isOrientable_of_isPLBall hK)
  have hJ : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  obtain ⟨A, hAfin, hA, -, hAN, -⟩ := hρ.exists_annulus_complex hJ zero_lt_one
  let _ : Finite A.faces := hAfin.to_subtype
  have hball := isPLBall_closure_sdiff_derivedNeighborhood_boundaryComplex K hK
  obtain ⟨R, hRfin, hRspace⟩ := hball.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 2 R.space := hRspace.symm ▸ hball
  refine ⟨R, hRfin, hR, hRspace, ?_⟩
  have hbd := boundaryComplex_space_of_closure_sdiff_of_boundary_subset K A R
    hK.isCombinatorialManifoldWithBoundary hA
    (hAN.symm ▸ derivedNeighborhood_space_subset K B) hR.isCombinatorialManifoldWithBoundary
    (by simpa only [hAN] using hRspace)
    (hAN.symm ▸ subcomplex_space_subset_derivedNeighborhood
      (boundaryComplex_faces_subset 2 K))
  simpa only [hAN] using hbd

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

open Classical in
theorem exists_isPLCellOn_graphResidualTriangle_boundary
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (s : SimplexIndex 𝒦 3) :
    ∃ B, IsPLCellOn 2 (graphResidualCell 𝒦 𝒦' s.1) B ∧
      B = graphResidualCell 𝒦 𝒦' s.1 ∩
        ⋃ w : VertexIndex 𝒦 𝒦', graphVertexCell 𝒦 𝒦' w := by
  classical
  let S₀ := simplexComplex s.1 (𝒦.complex.indep s.2.1)
  let B₀ := simplexBoundary s.1 (𝒦.complex.indep s.2.1)
  let S := restrict 𝒦'.complex (convexHull ℝ (s.1 : Set Ea))
  let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
  let L₀ := restrict 𝒦.complex (𝒦.map ⁻¹' graphSkeletonSpace 𝒦)
  let N := (derivedNeighborhood 𝒦'.complex L).space
  have hS₀space : S₀.space = convexHull ℝ (s.1 : Set Ea) :=
    simplexComplex_space _ _ (𝒦.complex.nonempty_of_mem_faces s.2.1)
  have hS₀K : S₀.faces ⊆ 𝒦.complex.faces :=
    fun _ ht => 𝒦.complex.down_closed s.2.1 ht.2 ht.1
  have hSsub : IsSubdivision S S₀ := by
    simpa only [hS₀space] using hsub.restrict S₀ hS₀K
  have hSspace : S.space = convexHull ℝ (s.1 : Set Ea) := hSsub.space_eq.trans hS₀space
  have hS₀ : IsPLBall 2 S₀.space := hS₀space.symm ▸
    isPLBall_convexHull_of_affineIndependent s.1 (𝒦.complex.indep s.2.1) s.2.2
  have hS : IsPLBall 2 S.space := hSsub.space_eq.symm ▸ hS₀
  let _ : Finite S₀.faces := (simplexComplex_faces_finite _ _).to_subtype
  let _ : Finite S.faces := (𝒦'.restrict_faces_finite_of_isCompact
    (s.1.finite_toSet.isCompact_convexHull ℝ)
      ((𝒦.complex.convexHull_subset_space s.2.1).trans hsub.space_eq.symm.subset)).to_subtype
  have hSbd : (boundaryComplex 2 S).space = B₀.space := by
    rw [boundaryComplex_space_of_isSubdivision S₀ S hS₀.isCombinatorialManifoldWithBoundary
      hSsub, show boundaryComplex 2 S₀ = B₀ from
        boundaryComplex_simplexComplex (𝒦.complex.indep s.2.1) s.2.2]
  have hLspace : L.space = L₀.space :=
    (isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap).space_eq
  have hcore : L.space ∩ S.space = (boundaryComplex 2 S).space := by
    rw [hSbd, hLspace, hSspace, ← hS₀space,
      ← restrict_space_eq_inter_of_faces_subset 𝒦.complex L₀ S₀
        (restrict_faces_subset _ _) hS₀K, hS₀space,
      restrict_graph_core_triangle_eq_simplexBoundary 𝒦 s]
  have hLS : restrict L S.space = boundaryComplex 2 S :=
    eq_of_faces_subset_of_space_eq _ _ S
      (fun _ hs => ((mem_restrict_faces_iff_of_faces_subset 𝒦'.complex L S
        (restrict_faces_subset _ _) (restrict_faces_subset _ _)).mp hs).2)
      (boundaryComplex_faces_subset 2 S)
      ((restrict_space_eq_inter_of_faces_subset 𝒦'.complex L S
        (restrict_faces_subset _ _) (restrict_faces_subset _ _)).trans hcore)
  have hNlocal : (derivedNeighborhood S (boundaryComplex 2 S)).space = N ∩ S.space := by
    rw [← hLS, derivedNeighborhood_restrict_core_eq 𝒦'.complex S L
      (restrict_faces_subset _ _) (restrict_faces_subset _ _),
      derivedNeighborhood_space_inter_subcomplex 𝒦'.complex S L (restrict_faces_subset _ _)]
  obtain ⟨R, hRfin, hR, hRspace, hRbd⟩ :=
    exists_residual_disk_boundary_eq_inter_derivedNeighborhood S hS
  let _ : Finite R.faces := hRfin.to_subtype
  have hReq : R.space = closure (convexHull ℝ (s.1 : Set Ea) \ N) := by
    rw [hRspace, hNlocal, hSspace]
    congr 1
    ext x
    exact ⟨fun hx => ⟨hx.1, fun hxN => hx.2 ⟨hxN, hx.1⟩⟩,
      fun hx => ⟨hx.1, fun hxN => hx.2 hxN.1⟩⟩
  have hRS : R.space ⊆ S.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space S).isClosed
  have hRK := hRS.trans (space_mono_of_faces_subset (restrict_faces_subset _ _))
  have himage : 𝒦'.map '' R.space = graphResidualCell 𝒦 𝒦' s.1 := by
    rw [hReq]
    exact image_closure_sdiff_derivedNeighborhood_eq_graphResidualCell hsub hmap s.2.1
  have hcell := 𝒦'.isPLCellOn_image_boundaryComplex R hRfin hRK (by omega) hR
  refine ⟨𝒦'.map '' (boundaryComplex 2 R).space, himage ▸ hcell, ?_⟩
  rw [hRbd, hNlocal, ← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans hRS),
    𝒦'.bijOn.injOn.image_inter hRK (derivedNeighborhood_space_subset 𝒦'.complex L), himage,
    iUnion_graphVertexCell]

theorem isPLCellOn_graphResidualTriangle_proper_faces
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (s : SimplexIndex 𝒦 3) :
    IsPLCellOn 2 (graphResidualCell 𝒦 𝒦' s.1)
      (⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.faceDisk s) \ {.faceDisk s},
        graphCutFamily 𝒦 𝒦' m) := by
  classical
  obtain ⟨B, hB, hBeq⟩ := exists_isPLCellOn_graphResidualTriangle_boundary hsub hmap s
  have hE : ∀ e : EdgeIndex 𝒦 𝒦', graphSplitCell 𝒦 𝒦' e ⊆
      ⋃ w : VertexIndex 𝒦 𝒦', graphVertexCell 𝒦 𝒦' w := by
    intro e
    obtain ⟨w, z, -, -, heq⟩ := exists_graphSplitCell_endpoints hsub hmap e
    exact (heq.subset.trans inter_subset_left).trans
      (subset_iUnion (graphVertexCell 𝒦 𝒦') w)
  suffices B = ⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.faceDisk s) \ {.faceDisk s},
      graphCutFamily 𝒦 𝒦' m by rw [← this]; exact hB
  rw [hBeq]
  apply Subset.antisymm
  · rintro x ⟨hxR, hxN⟩
    obtain ⟨w, hxw⟩ := mem_iUnion.mp hxN
    have hws := (graphVertexCell_inter_simplexBody_nonempty_iff hsub hmap w s.2.1).mp
      ⟨x, hxw, graphResidualCell_subset_simplexBody s.2.1 hxR⟩
    let a : ArcIndex 𝒦 𝒦' := ⟨(s, w), hws⟩
    exact mem_iUnion₂.mpr ⟨.faceArc a, ⟨inter_subset_right, by intro h; cases h⟩, hxw, hxR⟩
  · refine iUnion₂_subset fun l hl => ?_
    have hsubR : graphCutFamily 𝒦 𝒦' l ⊆ graphResidualCell 𝒦 𝒦' s.1 := hl.1
    have hne : l ≠ .faceDisk s := hl.2
    refine subset_inter hsubR ?_
    cases l with
    | vertexBall w => exact subset_iUnion (graphVertexCell 𝒦 𝒦') w
    | tetraBall t =>
        cases graphCutFamily_subset_strict_on_tetrahedra hsub hmap t (.faceDisk s) hsubR
    | splitDisk e => exact hE e
    | faceDisk t =>
        exact (hne (congrArg Label.faceDisk
          ((graphResidualTriangle_subset_iff hsub hmap t s).mp hsubR))).elim
    | patch p =>
        exact inter_subset_right.trans (subset_iUnion (graphVertexCell 𝒦 𝒦') p.1.2)
    | faceArc a =>
        exact inter_subset_left.trans (subset_iUnion (graphVertexCell 𝒦 𝒦') a.1.2)
    | edgeArc i => exact inter_subset_right.trans (hE i.1.2)
    | markedPoint p => exact inter_subset_left.trans (hE p.1.2)

end DifferentialGeometry.Topology.PiecewiseLinear

end GraphFaceBoundary

section GraphPatchBoundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_graphDualCell_residual_boundary
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : L.faces ⊆ (boundaryComplex 3 K).faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {v : E} (hv : {v} ∈ L.faces) :
    ∃ P : Geometry.SimplicialComplex ℝ E, P.faces.Finite ∧ IsPLBall 2 P.space ∧
      P.space = (graphDualCell K L v).space ∩
        closure (K.space \ (derivedNeighborhood K L).space) ∧
      (boundaryComplex 2 P).space = P.space ∩ ((boundaryComplex 3 K).space ∪
        ⋃ e : {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e},
          (splittingDisk K e.1 (boundaryComplex_faces_subset 3 K (hL e.2.1))).space) := by
  classical
  let C := graphDualCell K L v
  let S := boundaryComplex 3 C
  let I := {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e}
  let D := C.space ∩ (boundaryComplex 3 K).space ∪
    ⋃ e : I, (splittingDisk K e.1 (boundaryComplex_faces_subset 3 K (hL e.2.1))).space
  let _ : Finite C.faces := (graphDualCell_faces_finite K L v).to_subtype
  let _ : Finite S.faces := (boundaryComplex_faces_finite 3 C).to_subtype
  have hIfin : {e : Finset E | e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e}.Finite :=
    (Set.toFinite K.faces).subset fun _ he => boundaryComplex_faces_subset 3 K (hL he.1)
  let _ : Finite I := hIfin.to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  have hLK := hL.trans (boundaryComplex_faces_subset 3 K)
  have hC : IsPLBall 3 C.space := hK.isPLBall_graphDualCell K L hLK hcard hv
  have hS : IsCombinatorialManifold 2 S :=
    isCombinatorialManifold_boundaryComplex C hC.isCombinatorialManifoldWithBoundary
  have hD : IsPLBall 2 D := by
    simpa only [Finset.mem_univ, iUnion_true] using
      hK.isPLBall_graphDualCell_boundary_contact K L hL hcard hv (Finset.univ : Finset I)
  have hDS : D ⊆ S.space := union_subset
    (inter_boundaryComplex_space_subset_of_subset K C hK
      hC.isCombinatorialManifoldWithBoundary
      ((graphDualCell_space_subset K L v).trans (derivedNeighborhood_space_subset K L)))
    (iUnion_subset fun e => hK.splittingDisk_subset_boundary_graphDualCell K L hLK hcard
      e.2.1 e.2.2.1 e.2.2.2)
  obtain ⟨A, hAfin, hAspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hA : IsPLBall 2 A.space := hAspace.symm ▸ hD
  have hpatch := hK.isPLBall_graphDualCell_inter_residual K L hL hcard hv
  obtain ⟨P, hPfin, hPspace⟩ := hpatch.isPolyhedron.exists_simplicialComplex
  let _ : Finite P.faces := hPfin.to_subtype
  have hP : IsPLBall 2 P.space := hPspace.symm ▸ hpatch
  have hPfree : P.space = closure (S.space \ A.space) := by
    rw [hPspace, graphDualCell_inter_residual_eq_free_boundary K L hK hL hcard hv, hAspace]
  have hSbd : (boundaryComplex 2 S).space = ∅ := by
    rw [Geometry.SimplicialComplex.space, hS.boundaryComplex_faces_eq_empty S]
    simp
  have hbd := boundaryComplex_space_of_closure_sdiff_of_boundary_subset S A P
    hS.isCombinatorialManifoldWithBoundary hA.isCombinatorialManifoldWithBoundary
    (hAspace.symm ▸ hDS) hP.isCombinatorialManifoldWithBoundary hPfree
    (by rw [hSbd]; exact empty_subset _)
  refine ⟨P, hPfin, hP, hPspace, ?_⟩
  rw [hbd, hAspace]
  ext x
  constructor
  · rintro ⟨hxP, hxD⟩
    exact ⟨hxP, hxD.imp And.right id⟩
  · rintro ⟨hxP, hxD⟩
    exact ⟨hxP, hxD.imp (fun hxB => ⟨(hPspace.subset hxP).1, hxB⟩) id⟩

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

open Classical in
theorem exists_isPLCellOn_graphPatch_boundary
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (t : SimplexIndex 𝒦 4) (w : VertexIndex 𝒦 𝒦')
    (hwt : Incident w.1 t.1) :
    ∃ B, IsPLCellOn 2 (graphVertexCell 𝒦 𝒦' w ∩
        graphResidualCell 𝒦 𝒦' t.1) B ∧
      B = (graphVertexCell 𝒦 𝒦' w ∩ graphResidualCell 𝒦 𝒦' t.1) ∩
        (simplexRim 𝒦 t.1 ∪ ⋃ e : EdgeIndex 𝒦 𝒦',
          graphSplitCell 𝒦 𝒦' e) := by
  classical
  let S₀ := simplexComplex t.1 (𝒦.complex.indep t.2.1)
  let B₀ := simplexBoundary t.1 (𝒦.complex.indep t.2.1)
  let S := restrict 𝒦'.complex (convexHull ℝ (t.1 : Set Ea))
  let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
  let L₀ := restrict 𝒦.complex (𝒦.map ⁻¹' graphSkeletonSpace 𝒦)
  let G := restrict L S.space
  have hS₀space : S₀.space = convexHull ℝ (t.1 : Set Ea) :=
    simplexComplex_space _ _ (𝒦.complex.nonempty_of_mem_faces t.2.1)
  have hS₀K : S₀.faces ⊆ 𝒦.complex.faces :=
    fun _ ht => 𝒦.complex.down_closed t.2.1 ht.2 ht.1
  have hSsub : IsSubdivision S S₀ := by
    simpa only [hS₀space] using hsub.restrict S₀ hS₀K
  have hSspace : S.space = convexHull ℝ (t.1 : Set Ea) := hSsub.space_eq.trans hS₀space
  have hS₀ : IsPLBall 3 S₀.space := hS₀space.symm ▸
    isPLBall_convexHull_of_affineIndependent t.1 (𝒦.complex.indep t.2.1) t.2.2
  have hS : IsPLBall 3 S.space := hSsub.space_eq.symm ▸ hS₀
  let _ : Finite S₀.faces := (simplexComplex_faces_finite _ _).to_subtype
  let _ : Finite S.faces := (𝒦'.restrict_faces_finite_of_isCompact
    (t.1.finite_toSet.isCompact_convexHull ℝ)
      ((𝒦.complex.convexHull_subset_space t.2.1).trans hsub.space_eq.symm.subset)).to_subtype
  have hSbd : (boundaryComplex 3 S).space = B₀.space := by
    rw [boundaryComplex_space_of_isSubdivision S₀ S hS₀.isCombinatorialManifoldWithBoundary
      hSsub, show boundaryComplex 3 S₀ = B₀ from
        boundaryComplex_simplexComplex (𝒦.complex.indep t.2.1) t.2.2]
  have hcore := isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap
  have hGS : G.faces ⊆ S.faces := fun f hf =>
    ((mem_restrict_faces_iff_of_faces_subset 𝒦'.complex L S
      (restrict_faces_subset _ _) (restrict_faces_subset _ _)).mp hf).2
  have hGB : G.faces ⊆ (boundaryComplex 3 S).faces := by
    intro f hf
    have hfS := hGS hf
    have hcen : f.centroid ℝ id ∈ convexHull ℝ (f : Set Ea) :=
      f.centroid_mem_convexHull (S.nonempty_of_mem_faces hfS)
    have hxL : f.centroid ℝ id ∈ L₀.space := hcore.space_eq ▸
      L.convexHull_subset_space hf.1 hcen
    obtain ⟨q, hq, hxq⟩ := L₀.mem_space_iff.mp hxL
    obtain ⟨hqK, hqcard⟩ := (mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp hq
    have hxqt : f.centroid ℝ id ∈ convexHull ℝ ((q ∩ t.1 : Finset Ea) : Set Ea) := by
      rw [Finset.coe_inter, ← 𝒦.complex.convexHull_inter_convexHull hqK t.2.1]
      exact ⟨hxq, hfS.2 hcen⟩
    have hqne : (q ∩ t.1).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hxqt
      simp only [Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hxqt
    have hqB : q ∩ t.1 ∈ B₀.faces := by
      refine ⟨Finset.inter_subset_right, hqne, ?_⟩
      intro heq
      have hle := Finset.card_le_card (Finset.inter_subset_left : q ∩ t.1 ⊆ q)
      rw [heq, t.2.2] at hle
      omega
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 S) hfS
      (centroid_mem_openSimplex (S.nonempty_of_mem_faces hfS))
    rw [hSbd]
    exact B₀.convexHull_subset_space hqB hxqt
  have hcard : ∀ f ∈ G.faces, f.card ≤ 2 := fun f hf =>
    hcore.card_le (fun q hq => ((mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp hq).2)
      hf.1
  let v := w.1.centroid ℝ id
  have hvS : {v} ∈ S.faces := by
    rw [show ({v} : Finset Ea) = w.1 from (vertexIndex_eq_singleton_centroid w).symm]
    exact ⟨w.2.1, convexHull_min hwt (convex_convexHull ℝ (t.1 : Set Ea))⟩
  have hvG : {v} ∈ G.faces :=
    ⟨singleton_centroid_mem_graphCore w, hSspace.symm ▸ hvS.2⟩
  obtain ⟨P, hPfin, hP, hPspace, hPbd⟩ := exists_graphDualCell_residual_boundary
    S G hS.isCombinatorialManifoldWithBoundary hGB hcard hvG
  let _ : Finite P.faces := hPfin.to_subtype
  have hres : closure (convexHull ℝ (t.1 : Set Ea) \
      (derivedNeighborhood 𝒦'.complex L).space) =
      closure (S.space \ (derivedNeighborhood S G).space) := by
    congr 1
    rw [show G = restrict L S.space from rfl,
      derivedNeighborhood_restrict_core_eq 𝒦'.complex S L
        (restrict_faces_subset _ _) (restrict_faces_subset _ _),
      ← derivedNeighborhood_space_inter_subcomplex 𝒦'.complex S L (restrict_faces_subset _ _),
      hSspace]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  let C := closure (convexHull ℝ (t.1 : Set Ea) \
    (derivedNeighborhood 𝒦'.complex L).space)
  have hCS : C ⊆ S.space := hSspace.symm ▸
    closure_minimal sdiff_subset (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hCK : C ⊆ 𝒦'.complex.space :=
    hCS.trans (space_mono_of_faces_subset (restrict_faces_subset _ _))
  have hvertex : (graphDualCell 𝒦'.complex L v).space ⊆ 𝒦'.complex.space :=
    (graphDualCell_space_subset _ _ _).trans (derivedNeighborhood_space_subset _ _)
  have hPraw : P.space = (graphDualCell 𝒦'.complex L v).space ∩ C := by
    rw [← inter_eq_right.mpr hCS, ← inter_assoc,
      graphDualCell_space_inter_subcomplex 𝒦'.complex S L (restrict_faces_subset _ _) hvS]
    have hg : graphDualCell S G v = graphDualCell S L v :=
      graphDualCell_restrict_core_eq 𝒦'.complex S L
        (restrict_faces_subset _ _) (restrict_faces_subset _ _) v
    simpa only [hg, C, hres] using hPspace
  have hPK : P.space ⊆ 𝒦'.complex.space := hPraw.subset.trans (inter_subset_left.trans hvertex)
  have hPS : P.space ⊆ S.space := hPraw.subset.trans (inter_subset_right.trans hCS)
  have himage : 𝒦'.map '' P.space = graphVertexCell 𝒦 𝒦' w ∩
      graphResidualCell 𝒦 𝒦' t.1 := by
    rw [hPraw, 𝒦'.bijOn.injOn.image_inter hvertex hCK,
      image_closure_sdiff_derivedNeighborhood_eq_graphResidualCell hsub hmap t.2.1]
    rfl
  have hB₀K : B₀.space ⊆ 𝒦'.complex.space :=
    (show B₀.space ⊆ convexHull ℝ (t.1 : Set Ea) from fun x hx => by
      obtain ⟨q, hq, hxq⟩ := B₀.mem_space_iff.mp hx
      exact convexHull_mono (Finset.coe_subset.mpr hq.1) hxq).trans
      ((𝒦.complex.convexHull_subset_space t.2.1).trans hsub.space_eq.symm.subset)
  have hrim : 𝒦'.map '' B₀.space = simplexRim 𝒦 t.1 := by
    rw [hmap]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, hq, hxq⟩ := B₀.mem_space_iff.mp hx
      exact mem_iUnion₂.mpr ⟨q, Finset.ssubset_iff_subset_ne.mpr ⟨hq.1, hq.2.2⟩,
        x, hxq, rfl⟩
    · intro x hx
      obtain ⟨q, hq, y, hy, rfl⟩ := mem_iUnion₂.mp hx
      have hqne : q.Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hy
        simp only [Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hy
      exact ⟨y, B₀.convexHull_subset_space ⟨hq.subset, hqne, hq.ne⟩ hy, rfl⟩
  have hcell := 𝒦'.isPLCellOn_image_boundaryComplex P hPfin hPK (by omega) hP
  refine ⟨𝒦'.map '' (boundaryComplex 2 P).space, himage ▸ hcell, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyP, hy⟩ := hPbd.subset hy
    refine ⟨himage.subset (mem_image_of_mem _ hyP), ?_⟩
    rcases hy with hyB | hyE
    · exact Or.inl (hrim.subset (mem_image_of_mem _ (hSbd ▸ hyB)))
    · obtain ⟨e, hye⟩ := mem_iUnion.mp hyE
      have heS : e.1 ∈ S.faces := hGS e.2.1
      let e' : EdgeIndex 𝒦 𝒦' := ⟨e.1, heS.1, e.2.2.1, by
        rintro _ ⟨z, hz, rfl⟩
        exact e.2.1.1.2 hz⟩
      refine Or.inr (mem_iUnion.mpr ⟨e', ?_⟩)
      exact mem_image_of_mem _ ((splittingDisk_space_inter_subcomplex 𝒦'.complex S
        (restrict_faces_subset _ _) heS).symm.subset hye).1
  · rintro x ⟨hxP, hx⟩
    obtain ⟨y, hyP, rfl⟩ := himage.symm.subset hxP
    refine mem_image_of_mem _ (hPbd.symm.subset ⟨hyP, ?_⟩)
    rcases hx with hxB | hxE
    · obtain ⟨z, hz, hzy⟩ := hrim.symm.subset hxB
      have hzy' : z = y := 𝒦'.bijOn.injOn (hB₀K hz) (hPK hyP) hzy
      exact Or.inl (hSbd.symm ▸ hzy' ▸ hz)
    · obtain ⟨e, hye⟩ := mem_iUnion.mp hxE
      have het : Incident e.1 t.1 :=
        (graphSplitCell_inter_simplexBody_nonempty_iff hsub hmap e t.2.1).mp
          ⟨_, hye, graphResidualCell_subset_simplexBody t.2.1 hxP.2⟩
      have hwe := vertex_subset_edge_of_graphVertexCell_inter_splitCell_nonempty
        hsub hmap w e ⟨_, hxP.1, hye⟩
      have heS : e.1 ∈ S.faces := ⟨e.2.1,
        convexHull_min het (convex_convexHull ℝ (t.1 : Set Ea))⟩
      have heG : e.1 ∈ G.faces := ⟨⟨e.2.1, fun z hz => e.2.2.2 (mem_image_of_mem _ hz)⟩,
        hSspace.symm ▸ heS.2⟩
      have hve : v ∈ e.1 := hwe (by
        rw [vertexIndex_eq_singleton_centroid w]
        exact Finset.mem_singleton_self _)
      obtain ⟨z, hz, hzy⟩ := hye
      have hyE := (𝒦'.bijOn.injOn (splittingDisk_space_subset _ e.2.1 hz)
        (hPK hyP) hzy) ▸ hz
      refine Or.inr (mem_iUnion.mpr ⟨⟨e.1, heG, e.2.2.1, hve⟩, ?_⟩)
      exact (splittingDisk_space_inter_subcomplex 𝒦'.complex S
        (restrict_faces_subset _ _) heS).subset ⟨hyE, hPS hyP⟩

open Classical in
theorem isPLCellOn_graphPatch_proper_faces
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (p : PatchIndex 𝒦 𝒦') :
    IsPLCellOn 2 (graphCutFamily 𝒦 𝒦' (.patch p))
      (⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.patch p) \ {.patch p},
        graphCutFamily 𝒦 𝒦' m) := by
  classical
  let C := graphVertexCell 𝒦 𝒦'
  let R := graphResidualCell 𝒦 𝒦'
  let E := graphSplitCell 𝒦 𝒦'
  obtain ⟨B, hB, hBeq⟩ := exists_isPLCellOn_graphPatch_boundary hsub hmap
    p.1.1 p.1.2 p.2
  have hcell : IsPLCellOn 2 (graphCutFamily 𝒦 𝒦' (.patch p)) B := by
    simpa only [graphCutFamily, inter_comm] using hB
  have htriangle : ∀ s : SimplexIndex 𝒦 3,
      (R s.1 ∩ R p.1.1.1).Nonempty → s.1 ⊆ p.1.1.1 := by
    intro s ⟨x, hx⟩
    have hxI := (graphResidualCell_inter hsub hmap s.2.1 p.1.1.2.1).subset hx
    by_contra hnot
    have hne : s.1 ∩ p.1.1.1 ≠ s.1 := fun heq => hnot (heq ▸ Finset.inter_subset_right)
    have hcard : (s.1 ∩ p.1.1.1).card ≤ 2 := by
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩)
      omega
    rcases (s.1 ∩ p.1.1.1).eq_empty_or_nonempty with hem | hnon
    · simp [hem, graphResidualCell, simplexBody] at hxI
    · rw [graphResidualCell_eq_empty_of_card_le_two hsub hmap
        (𝒦.complex.down_closed s.2.1 Finset.inter_subset_left hnon) hcard] at hxI
      exact hxI
  have hrim (s : SimplexIndex 𝒦 3) (hst : s.1 ⊆ p.1.1.1) :
      R s.1 ⊆ simplexRim 𝒦 p.1.1.1 := by
    intro x hx
    have hproper : s.1 ⊂ p.1.1.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hst, fun heq => by
      have := congrArg Finset.card heq
      rw [s.2.2, p.1.1.2.2] at this
      omega⟩
    exact mem_iUnion₂.mpr ⟨s.1, hproper,
      graphResidualCell_subset_simplexBody s.2.1 hx⟩
  suffices B = ⋃ m ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') (.patch p) \ {.patch p},
      graphCutFamily 𝒦 𝒦' m by rw [← this]; exact hcell
  rw [hBeq]
  apply Subset.antisymm
  · rintro x ⟨⟨hxC, hxR⟩, hx⟩
    rcases hx with hxrim | hxE
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxrim
      change q ⊂ p.1.1.1 at hq
      have hqne : q.Nonempty := by
        by_contra h
        simp [Finset.not_nonempty_iff_eq_empty.mp h, simplexBody] at hxq
      have hqK := 𝒦.complex.down_closed p.1.1.2.1 hq.subset hqne
      have hxRq : x ∈ R q :=
        (graphResidualCell_inter_simplexBody hsub hmap hqK p.1.1.2.1
          hq.subset).subset ⟨hxR, hxq⟩
      have hqcard : q.card = 3 := by
        have hlt := Finset.card_lt_card hq
        rw [p.1.1.2.2] at hlt
        by_contra h3
        have hsmall : q.card ≤ 2 := by omega
        have hem := graphResidualCell_eq_empty_of_card_le_two hsub hmap hqK hsmall
        exact Set.notMem_empty x (hem ▸ hxRq)
      let s : SimplexIndex 𝒦 3 := ⟨q, hqK, hqcard⟩
      have hws := (graphVertexCell_inter_simplexBody_nonempty_iff
        hsub hmap p.1.2 hqK).mp ⟨x, hxC, hxq⟩
      let a : ArcIndex 𝒦 𝒦' := ⟨(s, p.1.2), hws⟩
      have hsubR : R q ⊆ R p.1.1.1 := graphResidualCell_mono_of_incident
        fun y hy => subset_convexHull ℝ _ (hq.subset hy)
      exact mem_iUnion₂.mpr ⟨.faceArc a,
        ⟨fun y hy => ⟨hsubR hy.2, hy.1⟩, by simp⟩, hxC, hxRq⟩
    · obtain ⟨e, hxe⟩ := mem_iUnion.mp hxE
      have het := (graphSplitCell_inter_simplexBody_nonempty_iff
        hsub hmap e p.1.1.2.1).mp
          ⟨x, hxe, graphResidualCell_subset_simplexBody p.1.1.2.1 hxR⟩
      have hwe := vertex_subset_edge_of_graphVertexCell_inter_splitCell_nonempty
        hsub hmap p.1.2 e ⟨x, hxC, hxe⟩
      have heC := graphSplitCell_subset_vertex_of_subset hsub hmap p.1.2 e hwe
      let a : EdgeArcIndex 𝒦 𝒦' := ⟨(p.1.1, e), het⟩
      exact mem_iUnion₂.mpr ⟨.edgeArc a,
        ⟨fun y hy => ⟨hy.1, heC hy.2⟩, by simp⟩, hxR, hxe⟩
  · refine iUnion₂_subset fun l hl => ?_
    have hsubP : graphCutFamily 𝒦 𝒦' l ⊆
        graphCutFamily 𝒦 𝒦' (.patch p) := hl.1
    have hsubR := hsubP.trans inter_subset_left
    refine subset_inter (fun x hx => ⟨(hsubP hx).2, (hsubP hx).1⟩) ?_
    cases l with
    | vertexBall w =>
        have hdim := (isPLCellOn_graphVertexCell hsub hmap
          hK'.isCombinatorialManifoldWithBoundary w).dim_le_of_subset hcell hsubP
        omega
    | tetraBall t =>
        cases graphCutFamily_subset_strict_on_tetrahedra hsub hmap t (.patch p) hsubP
    | splitDisk e => exact fun x hx => Or.inr (mem_iUnion.mpr ⟨e, hx⟩)
    | faceDisk s =>
        have hst := (graphResidualCell_subset_iff hsub hmap s.2.1 p.1.1.2.1
          (by omega)).mp hsubR
        exact fun x hx => Or.inl (hrim s hst hx)
    | patch q =>
        rcases graphCutFamily_subset_strict_on_patches hsub hmap q (.patch p) hsubP
          with heq | hdim
        · exact (hl.2 heq).elim
        · simp only [dim] at hdim
          omega
    | faceArc a =>
        obtain ⟨A, hA⟩ := exists_isPLCellOn_graphVertexCell_inter_residualTriangle
          hsub hmap a.1.1 a.1.2 a.2
        obtain ⟨x, hx⟩ := hA.nonempty
        have hst := htriangle a.1.1 ⟨x, hx.2, hsubR hx⟩
        exact fun y hy => Or.inl (hrim a.1.1 hst hy.2)
    | edgeArc a => exact fun x hx => Or.inr (mem_iUnion.mpr ⟨a.1.2, hx.2⟩)
    | markedPoint a => exact fun x hx => Or.inr (mem_iUnion.mpr ⟨a.1.2, hx.1⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

end GraphPatchBoundary
