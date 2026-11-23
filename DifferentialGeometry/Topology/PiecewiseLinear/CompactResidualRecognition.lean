/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactResidualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCoreComplex
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexGeometry

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem restrict_subcomplex_eq_self {M K : Geometry.SimplicialComplex ℝ E3}
    (hKM : K.faces ⊆ M.faces) : restrict M K.space = K := by
  ext s
  rw [mem_restrict_faces_iff_of_faces_subset M M K subset_rfl hKM]
  exact ⟨fun hs => hs.2, fun hs => ⟨hKM hs, hs⟩⟩

theorem isPLCellOn_of_isPLBall_restrict_space
    (R : Geometry.SimplicialComplex ℝ E3) [Finite R.faces] {n : ℕ} {P : Set E3}
    (hP : IsPLBall n P) (hRP : (restrict R P).space = P) :
    IsPLCellOn n P (boundaryComplex n (restrict R P)).space := by
  classical
  let _ : Finite (restrict R P).faces := (restrict_faces_finite R P).to_subtype
  cases n with
  | zero =>
    obtain ⟨r, hr⟩ := hP
    have hcell := isPLCellOn_id_of_isPLBall hr
    have hb : (boundaryComplex 0 (restrict R P)).space = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨s, ⟨-, t, ht, -, hcard, -⟩, -⟩ :=
        (boundaryComplex 0 (restrict R P)).mem_space_iff.mp hx
      have hpos := Finset.card_pos.mpr ((restrict R P).nonempty_of_mem_faces ht)
      omega
    simpa only [stdSimplexBoundary_zero, image_empty, hb] using hcell
  | succ n =>
    obtain ⟨r, hr⟩ := hP
    have hcell := isPLCellOn_id_of_isPLBall hr
    rw [hr.image_stdSimplexBoundary_eq_boundaryComplex (restrict R P) hRP] at hcell
    exact hcell

theorem compactDualResidualCell_eq_derived_triangle
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (s : CompactSimplexIndex K 3) :
    compactDualResidualCell M K s.1 =
      (derivedNeighborhoodCell (restrict M (convexHull ℝ (s.1 : Set E3))) s.1).space := by
  have hMK := restrict_subcomplex_eq_self hKM
  let s' : CompactSimplexIndex (restrict M K.space) 3 :=
    ⟨s.1, by simpa only [hMK] using s.2⟩
  have h := closure_convexHull_sdiff_iUnion_graphDualCell_of_card_eq_three (M := M)
    (C := K.space) s'
  simpa only [compactDualResidualCell, compactDualNeighborhood, hMK, s'] using h

theorem compactDualResidualCell_eq_derived_tetrahedron
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (t : CompactSimplexIndex K 4) :
    compactDualResidualCell M K t.1 =
      (derivedNeighborhoodCell (restrict M (convexHull ℝ (t.1 : Set E3))) t.1).space ∪
        ⋃ s ∈ t.1.powersetCard 3,
          (derivedNeighborhoodCell (restrict M (convexHull ℝ (t.1 : Set E3))) s).space := by
  have hMK := restrict_subcomplex_eq_self hKM
  let t' : CompactSimplexIndex (restrict M K.space) 4 :=
    ⟨t.1, by simpa only [hMK] using t.2⟩
  have h := closure_convexHull_sdiff_iUnion_graphDualCell_of_card_eq_four (M := M)
    (C := K.space) t'
  simpa only [compactDualResidualCell, compactDualNeighborhood, hMK, t'] using h

theorem isPLBall_compactDualResidualCell_triangle
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (s : CompactSimplexIndex K 3) :
    IsPLBall 2 (compactDualResidualCell M K s.1) := by
  rw [compactDualResidualCell_eq_derived_triangle M K hKM s]
  exact isPLBall_derivedNeighborhoodCell_restrict_of_card_eq_three (hKM s.2.1) s.2.2

theorem isPLBall_compactDualResidualCell_tetrahedron
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (t : CompactSimplexIndex K 4) :
    IsPLBall 3 (compactDualResidualCell M K t.1) := by
  rw [compactDualResidualCell_eq_derived_tetrahedron M K hKM t]
  exact isPLBall_residualCell_of_card_eq_four (hKM t.2.1) t.2.2

theorem restrict_compactDualResidualCell_space
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) {s : Finset E3} (hs : s ∈ K.faces) :
    (restrict (secondDerived M) (compactDualResidualCell M K s)).space =
      compactDualResidualCell M K s := by
  classical
  let L := restrict K (compactGraphSkeleton K)
  let A := secondDerived (restrict M (convexHull ℝ (s : Set E3)))
  let B := derivedNeighborhood M L
  let G := subcomplexGeneratedBy A B.facesᶜ
  have hAR : A.faces ⊆ (secondDerived M).faces :=
    secondDerived_faces_subset (restrict_faces_subset M _)
  have hBR : B.faces ⊆ (secondDerived M).faces := derivedNeighborhood_faces_subset M L
  have hGR : G.faces ⊆ (secondDerived M).faces :=
    (subcomplexGeneratedBy_faces_subset A _).trans hAR
  let _ : Finite A.faces := ((Set.toFinite (secondDerived M).faces).subset hAR).to_subtype
  have hAspace : A.space = convexHull ℝ (s : Set E3) :=
    (secondDerived_isSubdivision _).space_eq.trans (restrict_convexHull_space (hKM hs))
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hN : compactDualNeighborhood M K = B.space := by
    change (⋃ v ∈ K.vertices, (graphDualCell M L v).space) = B.space
    rw [vertices_eq_setOf_restrict_compactGraphSkeleton]
    exact (iUnion_graphDualCell_space M L hLM).trans
      (congrArg (fun d : DecidableEq E3 => (@derivedNeighborhood E3 _ _ d M L).space)
        (Subsingleton.elim _ _))
  have hres : compactDualResidualCell M K s = G.space := by
    change closure (convexHull ℝ (s : Set E3) \ compactDualNeighborhood M K) = G.space
    rw [hN, ← hAspace]
    exact closure_space_sdiff_space_eq_subcomplexGeneratedBy (secondDerived M) A B hAR hBR
  rw [hres, restrict_space_eq_inter_of_faces_subset (secondDerived M)
    (secondDerived M) G subset_rfl hGR]
  exact inter_eq_right.mpr (space_mono_of_faces_subset hGR)

theorem isPLCellOn_compactDualFaceDisk
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (s : CompactSimplexIndex K 3) :
    IsPLCellOn 2 (compactDualCutCell M K hKM (.faceDisk s))
      (compactDualCutBoundary M K hKM (.faceDisk s)) := by
  exact isPLCellOn_of_isPLBall_restrict_space (secondDerived M)
    (isPLBall_compactDualResidualCell_triangle M K hKM s)
    (restrict_compactDualResidualCell_space M K hKM s.2.1)

theorem isPLCellOn_compactDualTetraBall
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (t : CompactSimplexIndex K 4) :
    IsPLCellOn 3 (compactDualCutCell M K hKM (.tetraBall t))
      (compactDualCutBoundary M K hKM (.tetraBall t)) := by
  exact isPLCellOn_of_isPLBall_restrict_space (secondDerived M)
    (isPLBall_compactDualResidualCell_tetrahedron M K hKM t)
    (restrict_compactDualResidualCell_space M K hKM t.2.1)

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem closure_convexHull_sdiff_derivedNeighborhood_eq_cells
    {K L : Geometry.SimplicialComplex ℝ E} (hL : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) :
    closure (convexHull ℝ (s : Set E) \ (derivedNeighborhood K L).space) =
      ⋃ t ∈ {t : Finset E | t ⊆ s ∧ t.Nonempty ∧ t ∉ L.faces},
        (derivedNeighborhoodCell (restrict K (convexHull ℝ (s : Set E))) t).space := by
  classical
  let S := restrict K (convexHull ℝ (s : Set E))
  have hfinite : S.faces.Finite := by
    rw [show S = simplexComplex s (K.indep hs) from restrict_convexHull_eq_simplexComplex K hs]
    exact simplexComplex_faces_finite s (K.indep hs)
  let _ : Finite S.faces := hfinite.to_subtype
  have hset : convexHull ℝ (s : Set E) \ (derivedNeighborhood K L).space =
      S.space \ (derivedNeighborhood S L).space := by
    rw [← derivedNeighborhood_space_inter_subcomplex K S L (restrict_faces_subset K _),
      show S.space = convexHull ℝ (s : Set E) from restrict_convexHull_space hs]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hset, closure_space_sdiff_derivedNeighborhood_space (restrict_faces_subset K _) hL]
  have hfaces (t : Finset E) :
      t ∈ (restrict K (convexHull ℝ (s : Set E))).faces ↔ t ⊆ s ∧ t.Nonempty := by
    rw [restrict_convexHull_eq_simplexComplex K hs]
    exact and_comm
  simp_rw [hfaces, and_assoc]

open Classical in
theorem closure_triangle_sdiff_derivedNeighborhood_eq_cell
    {K L : Geometry.SimplicialComplex ℝ E} (hL : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    (hcore : ∀ t ⊆ s, t.Nonempty → (t ∈ L.faces ↔ t.card ≤ 2)) :
    closure (convexHull ℝ (s : Set E) \ (derivedNeighborhood K L).space) =
      (derivedNeighborhoodCell (restrict K (convexHull ℝ (s : Set E))) s).space := by
  rw [closure_convexHull_sdiff_derivedNeighborhood_eq_cells hL hs]
  apply Subset.antisymm
  · refine iUnion₂_subset fun t ht => ?_
    have heq : t = s := by
      by_contra hne
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht.1, hne⟩)
      exact ht.2.2 ((hcore t ht.1 ht.2.1).mpr (by omega))
    subst t
    exact subset_rfl
  · exact subset_biUnion_of_mem (u := fun t =>
      (derivedNeighborhoodCell (restrict K (convexHull ℝ (s : Set E))) t).space)
      ⟨subset_rfl, K.nonempty_of_mem_faces hs, fun hmem => by
        have := (hcore s subset_rfl (K.nonempty_of_mem_faces hs)).mp hmem
        omega⟩

open Classical in
theorem closure_tetrahedron_sdiff_derivedNeighborhood_eq_cells
    {K L : Geometry.SimplicialComplex ℝ E} (hL : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 4)
    (hcore : ∀ t ⊆ s, t.Nonempty → (t ∈ L.faces ↔ t.card ≤ 2)) :
    closure (convexHull ℝ (s : Set E) \ (derivedNeighborhood K L).space) =
      (derivedNeighborhoodCell (restrict K (convexHull ℝ (s : Set E))) s).space ∪
        ⋃ t ∈ s.powersetCard 3,
          (derivedNeighborhoodCell (restrict K (convexHull ℝ (s : Set E))) t).space := by
  rw [closure_convexHull_sdiff_derivedNeighborhood_eq_cells hL hs]
  apply Subset.antisymm
  · refine iUnion₂_subset fun t ht => ?_
    have hlo : 3 ≤ t.card := by
      by_contra hlt
      exact ht.2.2 ((hcore t ht.1 ht.2.1).mpr (by omega))
    by_cases heq : t = s
    · subst t
      exact subset_union_left
    · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht.1, heq⟩)
      exact subset_union_of_subset_right (subset_biUnion_of_mem (u := fun t =>
        (derivedNeighborhoodCell (restrict K (convexHull ℝ (s : Set E))) t).space)
        (Finset.mem_powersetCard.mpr ⟨ht.1, by omega⟩)) _
  · refine union_subset ?_ (iUnion₂_subset fun t ht => ?_)
    · exact subset_biUnion_of_mem (u := fun t =>
        (derivedNeighborhoodCell (restrict K (convexHull ℝ (s : Set E))) t).space)
        ⟨subset_rfl, K.nonempty_of_mem_faces hs, fun hmem => by
          have := (hcore s subset_rfl (K.nonempty_of_mem_faces hs)).mp hmem
          omega⟩
    · obtain ⟨hts, htcard⟩ := Finset.mem_powersetCard.mp ht
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      exact subset_biUnion_of_mem (u := fun t =>
        (derivedNeighborhoodCell (restrict K (convexHull ℝ (s : Set E))) t).space)
        ⟨hts, hne, fun hmem => by
          have := (hcore t hts hne).mp hmem
          omega⟩

variable [FiniteDimensional ℝ E]

open Classical in
theorem isPLBall_closure_triangle_sdiff_derivedNeighborhood
    {K L : Geometry.SimplicialComplex ℝ E} (hL : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    (hcore : ∀ t ⊆ s, t.Nonempty → (t ∈ L.faces ↔ t.card ≤ 2)) :
    IsPLBall 2 (closure (convexHull ℝ (s : Set E) \ (derivedNeighborhood K L).space)) := by
  rw [closure_triangle_sdiff_derivedNeighborhood_eq_cell hL hs hcard hcore]
  let S := restrict K (convexHull ℝ (s : Set E))
  have hfinite : S.faces.Finite := by
    rw [show S = simplexComplex s (K.indep hs) from restrict_convexHull_eq_simplexComplex K hs]
    exact simplexComplex_faces_finite s (K.indep hs)
  let _ : Finite S.faces := hfinite.to_subtype
  have hball : IsPLBall (1 + 1) S.space := by
    rw [show S.space = convexHull ℝ (s : Set E) from restrict_convexHull_space hs]
    exact isPLBall_convexHull_of_affineIndependent s (K.indep hs) hcard
  exact hball.isCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell
    ⟨hs, subset_rfl⟩

open Classical in
theorem isPLBall_closure_tetrahedron_sdiff_derivedNeighborhood
    {K L : Geometry.SimplicialComplex ℝ E} (hL : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 4)
    (hcore : ∀ t ⊆ s, t.Nonempty → (t ∈ L.faces ↔ t.card ≤ 2)) :
    IsPLBall 3 (closure (convexHull ℝ (s : Set E) \ (derivedNeighborhood K L).space)) := by
  rw [closure_tetrahedron_sdiff_derivedNeighborhood_eq_cells hL hs hcard hcore]
  let S := restrict K (convexHull ℝ (s : Set E))
  have hfinite : S.faces.Finite := by
    rw [show S = simplexComplex s (K.indep hs) from restrict_convexHull_eq_simplexComplex K hs]
    exact simplexComplex_faces_finite s (K.indep hs)
  let _ : Finite S.faces := hfinite.to_subtype
  have hball : IsPLBall (2 + 1) S.space := by
    rw [show S.space = convexHull ℝ (s : Set E) from restrict_convexHull_space hs]
    exact isPLBall_convexHull_of_affineIndependent s (K.indep hs) hcard
  exact hball.isCombinatorialManifoldWithBoundary.isPLBall_union_derivedNeighborhoodCells_of_card
    ⟨hs, subset_rfl⟩ (s.powersetCard 3) (k := 3) (by norm_num) (by omega)
    (fun t ht => (Finset.mem_powersetCard.mp ht).1) (fun t ht => (Finset.mem_powersetCard.mp ht).2)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {U : Set X}

open Classical in
theorem LocallyFinitePLPieceIn.isPLBall_graphCut_triangle
    (T : LocallyFinitePLPieceIn E 3 X U) {s : Finset E}
    (hs : s ∈ T.complex.faces) (hcard : s.card = 3) :
    IsPLBall 2 (closure (convexHull ℝ (s : Set E) \ (derivedNeighborhood T.complex
      (restrict T.complex (T.map ⁻¹' graphSkeletonSpace T))).space)) := by
  apply isPLBall_closure_triangle_sdiff_derivedNeighborhood
    (restrict_faces_subset T.complex _) hs hcard
  intro t hts hne
  rw [mem_restrict_preimage_graphSkeletonSpace_iff]
  exact and_iff_right (T.complex.down_closed hs hts hne)

open Classical in
theorem LocallyFinitePLPieceIn.isPLBall_graphCut_tetrahedron
    (T : LocallyFinitePLPieceIn E 3 X U) {s : Finset E}
    (hs : s ∈ T.complex.faces) (hcard : s.card = 4) :
    IsPLBall 3 (closure (convexHull ℝ (s : Set E) \ (derivedNeighborhood T.complex
      (restrict T.complex (T.map ⁻¹' graphSkeletonSpace T))).space)) := by
  apply isPLBall_closure_tetrahedron_sdiff_derivedNeighborhood
    (restrict_faces_subset T.complex _) hs hcard
  intro t hts hne
  rw [mem_restrict_preimage_graphSkeletonSpace_iff]
  exact and_iff_right (T.complex.down_closed hs hts hne)

end DifferentialGeometry.Topology.PiecewiseLinear

end
