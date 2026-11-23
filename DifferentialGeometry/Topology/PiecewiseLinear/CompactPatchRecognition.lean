/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellSubgraph
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellResidualTrace
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexGeometry

@[expose] public section

open Set

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_graphDualCell_boundary_remainder
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hLB : L.faces ⊆ (boundaryComplex 3 K).faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {v : E} (hv : {v} ∈ L.faces) :
    let C := graphDualCell K L v
    let I := {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e}
    let U := (boundaryComplex 3 K).space ∪ ⋃ e : I,
      (splittingDisk K e.1 (boundaryComplex_faces_subset 3 K (hLB e.2.1))).space
    ∃ q : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        (closure ((boundaryComplex 3 C).space \ U)) ∧
      q '' stdSimplexBoundary 2 = closure ((boundaryComplex 3 C).space \ U) ∩ U := by
  let C := graphDualCell K L v
  let B := boundaryComplex 3 K
  let F := boundaryComplex 3 C
  let I := {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e}
  have hLK : L.faces ⊆ K.faces := hLB.trans (boundaryComplex_faces_subset 3 K)
  let D : I → Set E := fun e => (splittingDisk K e.1 (hLK e.2.1)).space
  let Z : Set E := C.space ∩ B.space
  let U : Set E := Z ∪ ⋃ e : I, D e
  let _ : Finite C.faces := (graphDualCell_faces_finite K L v).to_subtype
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  let _ : Finite F.faces := (boundaryComplex_faces_finite 3 C).to_subtype
  let _ : Finite I := ((Set.toFinite K.faces).subset
    (fun e he => hLK he.1) : {e : Finset E | e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e}.Finite).to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  have hC : IsPLBall 3 C.space := hK.isPLBall_graphDualCell K L hLK hcard hv
  have hCS : C.space ⊆ K.space :=
    (graphDualCell_space_subset K L v).trans (derivedNeighborhood_space_subset K L)
  have hF : IsPLSphere 2 F.space := isPLSphere_boundaryComplex_space_of_isPLBall C hC
  have hFm : IsCombinatorialManifoldWithBoundary 2 F :=
    (IsPLSphere.isCombinatorialManifold (n := 1) hF).isCombinatorialManifoldWithBoundary
  have hFC : F.space ⊆ C.space := boundaryComplex_space_subset 3 C
  have hZ : IsPLBall 2 Z :=
    hK.isPLBall_graphDualCell_inter_boundaryComplex K L hLK hcard hv (hLB hv)
  have hZF : Z ⊆ F.space :=
    hK.graphDualCell_inter_boundaryComplex_subset_boundary K L hLK hcard hv
  have hD : ∀ e : I, IsPLBall 2 (D e) := fun e =>
    hK.isPLBall_splittingDisk K (hLK e.2.1) e.2.2.1 (by norm_num : 1 ≤ 2)
  have hDC : ∀ e : I, D e ⊆ C.space := by
    intro e
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne
      (show 1 < e.1.card by rw [e.2.2.1]; norm_num) v
    have hinter := graphDualCell_space_inter_of_mem K L hLK hcard e.2.1 e.2.2.2 hw hwv.symm
    exact hinter.symm.subset.trans inter_subset_left
  have hDF : ∀ e : I, D e ⊆ F.space := by
    intro e
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne
      (show 1 < e.1.card by rw [e.2.2.1]; norm_num) v
    have hwL : {w} ∈ L.faces := L.down_closed e.2.1
      (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
    have hinter := graphDualCell_space_inter_of_mem K L hLK hcard e.2.1 e.2.2.2 hw hwv.symm
    have hW := hK.isPLBall_graphDualCell K L hLK hcard hwL
    have hWS := (graphDualCell_space_subset K L w).trans (derivedNeighborhood_space_subset K L)
    have hI : IsPLBall 2 (C.space ∩ (graphDualCell K L w).space) := hinter.symm ▸ hD e
    exact hinter.symm.subset.trans
      (hK.inter_subset_boundaryComplex_of_isPLBall C hC hCS hW hWS hI)
  have hZD : ∀ e : I, IsPLBall 1 (Z ∩ D e) := by
    intro e
    have heB : e.1 ∈ B.faces := hLB e.2.1
    have hEq : Z ∩ D e = (splittingDisk B e.1 heB).space := by
      calc
        _ = D e ∩ B.space := by
          ext x
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hDC e h.1, h.2⟩, h.1⟩⟩
        _ = _ := splittingDisk_space_inter_subcomplex K B (boundaryComplex_faces_subset 3 K) heB
    rw [hEq]
    exact (isCombinatorialManifold_boundaryComplex K hK).isCombinatorialManifoldWithBoundary
      |>.isPLBall_splittingDisk B heB e.2.2.1 (by norm_num : 1 ≤ 1)
  have hdis : ∀ e f : I, e ≠ f → Disjoint (D e) (D f) := by
    intro e f hef
    exact disjoint_splittingDisk_space K (hLK e.2.1) (hLK f.2.1)
      (fun h => hef (Subtype.ext h)) (e.2.2.1.trans f.2.2.1.symm)
  have hU : IsPLBall 2 U := by
    simpa only [Finset.mem_univ, iUnion_true, U] using
      hFm.isPLBall_union_iUnion_of_pairwiseDisjoint_in_surface hZ hZF Finset.univ D
        (fun e _ => hD e) (fun e _ => hDF e) (fun e _ => hZD e)
        (fun e _ f _ hef => hdis e f hef)
  have hUF : U ⊆ F.space := union_subset hZF (iUnion_subset hDF)
  have hrem : F.space \ (B.space ∪ ⋃ e : I, D e) = F.space \ U := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      rintro (hz | he)
      · exact hn (Or.inl hz.2)
      · exact hn (Or.inr he)
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      rintro (hb | he)
      · exact hn (Or.inl ⟨hFC hx, hb⟩)
      · exact hn (Or.inr he)
  obtain ⟨q, hq⟩ := hF.isPLBall_closure_sdiff hU hUF
  have hbd := hF.image_stdSimplexBoundary_complement hU hUF hq
  have hclosed : closure (F.space \ U) ⊆ F.space :=
    closure_minimal sdiff_subset hF.isPolyhedron.isClosed
  have hmeet : closure (F.space \ U) ∩ U =
      closure (F.space \ U) ∩ (B.space ∪ ⋃ e : I, D e) := by
    ext x
    constructor
    · rintro ⟨hx, hz | he⟩
      · exact ⟨hx, Or.inl hz.2⟩
      · exact ⟨hx, Or.inr he⟩
    · rintro ⟨hx, hb | he⟩
      · exact ⟨hx, Or.inl ⟨hFC (hclosed hx), hb⟩⟩
      · exact ⟨hx, Or.inr he⟩
  change ∃ q : (Fin 3 → ℝ) → E,
    IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      (closure (F.space \ (B.space ∪ ⋃ e : I, D e))) ∧
    q '' stdSimplexBoundary 2 = closure (F.space \ (B.space ∪ ⋃ e : I, D e)) ∩
      (B.space ∪ ⋃ e : I, D e)
  rw [hrem]
  exact ⟨q, hq, hbd.trans hmeet⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualNeighborhood_eq_derivedNeighborhood
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces) :
    compactDualNeighborhood M K =
      (derivedNeighborhood M (restrict K (compactGraphSkeleton K))).space := by
  unfold compactDualNeighborhood
  rw [vertices_eq_setOf_restrict_compactGraphSkeleton]
  exact (iUnion_graphDualCell_space M _ ((restrict_faces_subset K _).trans hKM)).trans
    (congrArg (fun d : DecidableEq E3 => (@derivedNeighborhood E3 _ _ d M
      (restrict K (compactGraphSkeleton K))).space) (Subsingleton.elim _ _))

open Classical in
theorem exists_isPLHomeomorphOn_compactDualPatch_with_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (x : CompactPatchIndex K K) :
    let S := restrict M (convexHull ℝ (x.1.1.1 : Set E3))
    let G := restrict (restrict K (compactGraphSkeleton K)) S.space
    let I := {e : Finset E3 // e ∈ G.faces ∧ e.card = 2 ∧ x.1.2.1.centroid ℝ id ∈ e}
    ∃ q : (Fin 3 → ℝ) → E3,
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (compactDualCutCell M K hKM (.patch x)) ∧
      q '' stdSimplexBoundary 2 = compactDualCutCell M K hKM (.patch x) ∩
        ((boundaryComplex 3 S).space ∪ ⋃ e : I,
          (splittingDisk M e.1 (hKM e.2.1.1.1)).space) := by
  dsimp only
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let t := x.1.1
  let w := x.1.2
  let v := w.1.centroid ℝ id
  let L := restrict K (compactGraphSkeleton K)
  let S := restrict M (convexHull ℝ (t.1 : Set E3))
  let G := restrict L S.space
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hSM : S.faces ⊆ M.faces := restrict_faces_subset M _
  have hGS : G.faces ⊆ S.faces := fun e he =>
    ((mem_restrict_faces_iff_of_faces_subset M L S hLM hSM).mp he).2
  have hGcard : ∀ e ∈ G.faces, e.card ≤ 2 :=
    fun e he => card_le_two_of_mem_restrict_compactGraphSkeleton he.1
  let _ : Finite S.faces := (restrict_faces_finite M _).to_subtype
  have hSsp : S.space = convexHull ℝ (t.1 : Set E3) := restrict_convexHull_space (hKM t.2.1)
  have hSball : IsPLBall 3 S.space := by
    rw [hSsp]
    exact isPLBall_convexHull_of_affineIndependent t.1 (M.indep (hKM t.2.1)) t.2.2
  have hS : IsCombinatorialManifoldWithBoundary 3 S := hSball.isCombinatorialManifoldWithBoundary
  have hSB : boundaryComplex 3 S = simplexBoundary t.1 (M.indep (hKM t.2.1)) := by
    dsimp only [S]
    rw [restrict_convexHull_eq_simplexComplex M (hKM t.2.1)]
    exact boundaryComplex_simplexComplex (M.indep (hKM t.2.1)) t.2.2
  have hGB : G.faces ⊆ (boundaryComplex 3 S).faces := by
    intro e he
    obtain ⟨hne, het⟩ := (mem_restrict_convexHull_faces_iff M (hKM t.2.1)).mp (hGS he)
    rw [hSB]
    refine ⟨het, hne, ?_⟩
    intro heq
    have hle := hGcard e he
    rw [heq, t.2.2] at hle
    omega
  have hvK : {v} ∈ K.faces := centroid_mem_vertices_compactVertexIndex w
  have hvt : v ∈ convexHull ℝ (t.1 : Set E3) := by
    apply x.2
    change v ∈ (w.1 : Set E3)
    rw [← singleton_centroid_eq_compactVertexIndex w]
    exact Finset.mem_singleton_self _
  have hvS : {v} ∈ S.faces :=
    ⟨hKM hvK, by simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff]
      using hvt⟩
  have hvL : {v} ∈ L.faces :=
    ⟨hvK, convexHull_subset_compactGraphSkeleton hvK (by simp)⟩
  have hvG : {v} ∈ G.faces := ⟨hvL, S.convexHull_subset_space hvS⟩
  have hN : compactDualNeighborhood M K = (derivedNeighborhood M L).space := by
    change (⋃ v ∈ K.vertices, (graphDualCell M L v).space) = _
    rw [vertices_eq_setOf_restrict_compactGraphSkeleton]
    exact iUnion_graphDualCell_space M L hLM
  have hres : compactDualResidualCell M K t.1 =
      closure (S.space \ (derivedNeighborhood S G).space) := by
    rw [compactDualResidualCell, hN,
      ← hSsp, DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhood_restrict_core_eq M S L hSM hLM]
    congr 1
    rw [← derivedNeighborhood_space_inter_subcomplex M S L hSM]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hresS : compactDualResidualCell M K t.1 ⊆ S.space := by
    rw [hres]
    exact closure_minimal sdiff_subset (isPolyhedron_space S).isClosed
  have hpatch : compactDualCutCell M K hKM (.patch x) =
      (graphDualCell S G v).space ∩ closure (S.space \ (derivedNeighborhood S G).space) := by
    change compactDualResidualCell M K t.1 ∩ (graphDualCell M L v).space = _
    calc
      _ = ((graphDualCell M L v).space ∩ S.space) ∩ compactDualResidualCell M K t.1 := by
        ext z
        exact ⟨fun h => ⟨⟨h.2, hresS h.1⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩
      _ = _ := by
        rw [graphDualCell_space_inter_subcomplex_restrict M S L hSM hLM hvS, hres]
  let I := {e : Finset E3 // e ∈ G.faces ∧ e.card = 2 ∧ v ∈ e}
  have hfree := graphDualCell_inter_residual_eq_boundary_remainder S G hS hGS hGcard hvG
  have hpatchFree := hpatch.trans hfree
  obtain ⟨q, hq, hqb⟩ :=
    hS.exists_isPLHomeomorphOn_graphDualCell_boundary_remainder S G hGB hGcard hvG
  have hq' : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      (compactDualCutCell M K hKM (.patch x)) := hpatchFree.symm ▸ hq
  refine ⟨q, hq', ?_⟩
  have hB : @boundaryComplex E3 _ _ dNative 3 S = boundaryComplex 3 S :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 3 S)
      (Subsingleton.elim _ _)
  rw [hB]
  have hb : q '' stdSimplexBoundary 2 = compactDualCutCell M K hKM (.patch x) ∩
      ((boundaryComplex 3 S).space ∪ ⋃ e : I, (splittingDisk S e.1 (hGS e.2.1)).space) := by
    rw [hpatchFree]
    exact hqb
  rw [hb]
  have hsplit (e : I) : (splittingDisk S e.1 (hGS e.2.1)).space =
      (splittingDisk M e.1 (hKM e.2.1.1.1)).space ∩ S.space :=
    (splittingDisk_space_inter_subcomplex M S hSM (hGS e.2.1)).symm
  have hPS : compactDualCutCell M K hKM (.patch x) ⊆ S.space :=
    fun z hz => hresS hz.1
  ext z
  constructor
  · rintro ⟨hp, hb | he⟩
    · exact ⟨hp, Or.inl hb⟩
    · obtain ⟨e, he⟩ := mem_iUnion.mp he
      rw [hsplit e] at he
      exact ⟨hp, Or.inr (mem_iUnion.mpr ⟨e, he.1⟩)⟩
  · rintro ⟨hp, hb | he⟩
    · exact ⟨hp, Or.inl hb⟩
    · obtain ⟨e, he⟩ := mem_iUnion.mp he
      refine ⟨hp, Or.inr (mem_iUnion.mpr ⟨e, ?_⟩)⟩
      rw [hsplit e]
      exact ⟨he, hPS hp⟩

open Classical in
theorem isPLBall_compactDualCutCell_patch
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (x : CompactPatchIndex K K) :
    IsPLBall 2 (compactDualCutCell M K hKM (.patch x)) := by
  obtain ⟨q, hq, -⟩ := exists_isPLHomeomorphOn_compactDualPatch_with_boundary M K hKM x
  exact ⟨q, hq⟩

end DifferentialGeometry.Topology.PiecewiseLinear
