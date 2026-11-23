/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualVertexBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary

@[expose] public section

section GraphDualCellCurveTrace

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem centroid_mem_upperLink_of_ssubset
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (ht : t ∈ K.faces) (hst : s ⊂ t) : t.centroid ℝ id ∈ (upperLink K s).space := by
  have hflag : IsFlag K {t} := by
    refine ⟨fun e he => (Finset.mem_singleton.mp he).symm ▸ ht, ?_⟩
    intro e he f hf
    rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hf]
    exact Or.inl subset_rfl
  have hmem : {t.centroid ℝ id} ∈ (upperLink K s).faces := by
    refine ⟨{t}, hflag, Finset.singleton_nonempty t, ?_, by simp⟩
    intro e he
    exact Finset.mem_singleton.mp he ▸ hst
  exact (upperLink K s).subset_space hmem (Finset.mem_singleton_self _)

open Classical in
theorem graphDualCell_inter_subcomplex_eq_dualCell
    (M H L : Geometry.SimplicialComplex ℝ E) [Finite H.faces]
    (hHM : H.faces ⊆ M.faces) (hLM : L.faces ⊆ M.faces) (hHL : H.faces ⊆ L.faces)
    {v : E} (hvH : {v} ∈ H.faces) :
    (graphDualCell M L v).space ∩ H.space = (dualCell H {v} hvH).space := by
  rw [graphDualCell_space_inter_subcomplex_restrict M H L hHM hLM hvH,
    restrict_eq_of_subcomplex L H hHL, graphDualCell_space_eq_inter H H hvH,
    closedStar_barycentricSubdivision_eq_dualCell H hvH]
  have hN : (derivedNeighborhood H H).space = H.space :=
    Subset.antisymm (derivedNeighborhood_space_subset H H)
      (subcomplex_space_subset_derivedNeighborhood Subset.rfl)
  rw [hN]
  apply inter_eq_right.mpr
  rw [← (barycentricSubdivision_isSubdivision H).space_eq]
  exact space_mono_of_faces_subset (dualCell_faces_subset H hvH)

variable [FiniteDimensional ℝ E]

open Classical in
theorem boundary_dualCell_vertex_eq_pair
    (H : Geometry.SimplicialComplex ℝ E) [Finite H.faces]
    (hH : IsCombinatorialManifold 1 H) {u v w : E}
    (hvH : {v} ∈ H.faces) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (h0 : {u, v} ∈ H.faces) (h1 : {v, w} ∈ H.faces) :
    (boundaryComplex 1 (dualCell H {v} hvH)).space =
      {({u, v} : Finset E).centroid ℝ id, ({v, w} : Finset E).centroid ℝ id} := by
  let _ : Finite (upperLink H {v}).faces := (upperLink_faces_finite H {v}).to_subtype
  have hbase : IsPLSphere 0 (upperLink H {v}).space :=
    hH.isPLSphere_upperLink H hvH (k := 0) (Finset.card_singleton _) (by omega)
  have hbd : (boundaryComplex 1 (dualCell H {v} hvH)).space = (upperLink H {v}).space :=
    (isConeBase_upperLink H hvH).boundaryComplex_space_of_isPLSphere hbase
  rw [hbd]
  have hp : ({u, v} : Finset E).centroid ℝ id ∈ (upperLink H {v}).space :=
    centroid_mem_upperLink_of_ssubset H h0 (Finset.ssubset_iff_subset_ne.mpr
      ⟨by simp, fun h => by have hc := congrArg Finset.card h; simp [huv] at hc⟩)
  have hq : ({v, w} : Finset E).centroid ℝ id ∈ (upperLink H {v}).space :=
    centroid_mem_upperLink_of_ssubset H h1 (Finset.ssubset_iff_subset_ne.mpr
      ⟨by simp, fun h => by have hc := congrArg Finset.card h; simp [hvw] at hc⟩)
  have hpq : ({u, v} : Finset E).centroid ℝ id ≠ ({v, w} : Finset E).centroid ℝ id := by
    apply centroid_ne_centroid_of_ne H h0 h1
    intro heq
    have hu : u ∈ ({v, w} : Finset E) := heq ▸ Finset.mem_insert_self u {v}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu.elim huv huw
  have hsub : {({u, v} : Finset E).centroid ℝ id,
      ({v, w} : Finset E).centroid ℝ id} ⊆ (upperLink H {v}).space := by
    intro x hx
    rcases hx with rfl | hx
    · exact hp
    · exact mem_singleton_iff.mp hx ▸ hq
  apply (Set.eq_of_subset_of_ncard_le hsub ?_ hbase.finite_of_zero).symm
  obtain ⟨a, b, hab, heq⟩ := isPLSphere_zero_iff.mp hbase
  rw [heq, ncard_pair hab, ncard_pair hpq]

open Classical in
theorem frontier_graphDualCell_inter_curve_subset_boundary
    (M H L : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hH : IsCombinatorialManifold 1 H)
    (hHM : H.faces ⊆ M.faces) (hLM : L.faces ⊆ M.faces) (hHL : H.faces ⊆ L.faces)
    (hcard : ∀ e ∈ L.faces, e.card ≤ 2) (hHint : H.space ⊆ interior M.space)
    {v : E} (hvH : {v} ∈ H.faces) :
    frontier (graphDualCell M L v).space ∩ H.space ⊆
      (boundaryComplex 1 (dualCell H {v} hvH)).space := by
  let _ : Finite H.faces := ((Set.toFinite M.faces).subset hHM).to_subtype
  let _ : Finite (upperLink H {v}).faces := (upperLink_faces_finite H {v}).to_subtype
  let _ : Finite (graphDualCell M L v).faces :=
    (graphDualCell_faces_finite M L v).to_subtype
  have hbase : IsPLSphere 0 (upperLink H {v}).space :=
    hH.isPLSphere_upperLink H hvH (k := 0) (Finset.card_singleton _) (by omega)
  have hbd : (boundaryComplex 1 (dualCell H {v} hvH)).space = (upperLink H {v}).space :=
    (isConeBase_upperLink H hvH).boundaryComplex_space_of_isPLSphere hbase
  rw [hbd]
  rintro x ⟨hxFr, hxH⟩
  have hxC : x ∈ (graphDualCell M L v).space :=
    (SimplicialComplex.isCompact_geometricSpace _).isClosed.frontier_subset hxFr
  have hxN : x ∈ interior (derivedNeighborhood M L).space := by
    have hxL := space_mono_of_faces_subset hHL hxH
    obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (derivedNeighborhood_mem_nhdsWithin hLM hxL)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Filter.inter_mem hU (mem_interior_iff_mem_nhds.mp (hHint hxH))) hUsub)
  have hxD : x ∈ ⋃ e : {e : Finset E // e ∈ L.faces ∧ e.card = 2},
      (splittingDisk M e.1 (hLM e.2.1)).space := by
    by_contra hn
    exact (frontier_graphDualCell_sdiff_splittingDisk_subset M L hLM hcard
      (hHL hvH) ⟨hxFr, hn⟩).2 hxN
  obtain ⟨e, hxe⟩ := mem_iUnion.mp hxD
  have heH : e.1 ∈ H.faces := mem_faces_of_dualCell_inter_subcomplex M H hHM
    (hLM e.2.1) (splittingDisk_space_subset_dualCell M (hLM e.2.1) hxe) hxH
  have hve : v ∈ e.1 := mem_of_graphDualCell_inter_splittingDisk_nonempty M L
    (hHM hvH) (hLM e.2.1) ⟨x, hxC, hxe⟩
  have hsplit : x ∈ (splittingDisk H e.1 heH).space := by
    rw [← splittingDisk_space_inter_subcomplex M H hHM heH]
    exact ⟨hxe, hxH⟩
  have hxdual := splittingDisk_space_subset_dualCell H heH hsplit
  have hsingle := dualCell_space_eq_singleton_of_card H heH
    (fun t ht => (hH.card_le H ht).trans_eq e.2.2.symm)
  have hxc : x = e.1.centroid ℝ id := by rwa [hsingle, mem_singleton_iff] at hxdual
  rw [hxc]
  apply centroid_mem_upperLink_of_ssubset H heH
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hve, ?_⟩
  intro heq
  have hc := congrArg Finset.card heq
  simp only [Finset.card_singleton, e.2.2] at hc
  omega

end DifferentialGeometry.Topology.PiecewiseLinear
end GraphDualCellCurveTrace

section SubcomplexBoundaryCover

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem boundaryComplex_space_subset_boundary_union_closure_sdiff {n : ℕ}
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A) (hAK : A.faces ⊆ K.faces) :
    (boundaryComplex (n + 1) A).space ⊆
      (boundaryComplex (n + 1) K).space ∪ closure (K.space \ A.space) := by
  let B := boundaryComplex (n + 1) A
  let _ : Finite B.faces := (boundaryComplex_faces_finite (n + 1) A).to_subtype
  have hB := isCombinatorialManifold_boundaryComplex A hA
  intro x hx
  obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
  obtain ⟨t, ht, hst, htc⟩ := hB.exists_face_superset_card_eq B hs
  have hxt := convexHull_mono (Finset.coe_subset.mpr hst) hxs
  by_cases htB : t ∈ (boundaryComplex (n + 1) K).faces
  · exact Or.inl ((boundaryComplex (n + 1) K).convexHull_subset_space htB hxt)
  · right
    have htA := boundaryComplex_faces_subset (n + 1) A ht
    obtain ⟨a, ha⟩ := (hA.mem_boundaryComplex_iff_unique_coface A htc).mp ht
    obtain ⟨b, c, hbc, hbcV⟩ := hK.codimension_one_cofaces_of_notMem_boundary K
      (hAK htA) htc htB
    have hbK : b ∉ t ∧ insert b t ∈ K.faces := hbcV.symm.subset (Or.inl rfl)
    have hcK : c ∉ t ∧ insert c t ∈ K.faces := hbcV.symm.subset (Or.inr rfl)
    have hex : ∃ w, w ∉ t ∧ insert w t ∈ K.faces ∧ insert w t ∉ A.faces := by
      by_cases hba : b = a
      · refine ⟨c, hcK.1, hcK.2, ?_⟩
        intro hcA
        have hca : c = a := ha.subset ⟨hcK.1, hcA⟩
        exact hbc (hba.trans hca.symm)
      · exact ⟨b, hbK.1, hbK.2, fun hbA => hba (ha.subset ⟨hbK.1, hbA⟩)⟩
    obtain ⟨w, -, hwK, hwA⟩ := hex
    rw [closure_space_sdiff_space_eq_subcomplexGeneratedBy K K A subset_rfl hAK]
    exact (subcomplexGeneratedBy K A.facesᶜ).convexHull_subset_space
      ⟨insert w t, ⟨hwK, hwA⟩, Finset.subset_insert w t, A.nonempty_of_mem_faces htA⟩ hxt

open Classical in
theorem boundaryComplex_space_eq_inter_boundary_union_closure_sdiff {n : ℕ}
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A) (hAK : A.faces ⊆ K.faces) :
    (boundaryComplex (n + 1) A).space = A.space ∩
      ((boundaryComplex (n + 1) K).space ∪ closure (K.space \ A.space)) := by
  apply Subset.antisymm
  · exact subset_inter (boundaryComplex_space_subset (n + 1) A)
      (boundaryComplex_space_subset_boundary_union_closure_sdiff K A hK hA hAK)
  · rintro x ⟨hxA, hxB | hxR⟩
    · exact inter_boundaryComplex_space_subset K A hK hA hAK ⟨hxA, hxB⟩
    · exact inter_closure_sdiff_space_subset_boundaryComplex K A hK hA hAK ⟨hxA, hxR⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end SubcomplexBoundaryCover

section GraphDualCellSurfaceTrace

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem frontier_derivedNeighborhood_inter_subcomplex_subset_closure_sdiff
    (M F L : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hFM : F.faces ⊆ M.faces) (hLM : L.faces ⊆ M.faces)
    (hFint : F.space ⊆ interior M.space) :
    frontier (derivedNeighborhood M L).space ∩ F.space ⊆
      closure (F.space \ (derivedNeighborhood M L).space) := by
  let _ : Finite F.faces := ((Set.toFinite M.faces).subset hFM).to_subtype
  rintro x ⟨hxN, hxF⟩
  have hxR : x ∈ closure (M.space \ (derivedNeighborhood M L).space) := by
    rw [frontier_eq_closure_inter_closure] at hxN
    apply mem_closure_iff.mpr
    intro O hO hxO
    obtain ⟨y, hyO, hyN⟩ := mem_closure_iff.mp hxN.2 (O ∩ interior M.space)
      (hO.inter isOpen_interior) ⟨hxO, hFint hxF⟩
    exact ⟨y, hyO.1, interior_subset hyO.2, hyN⟩
  rw [closure_space_sdiff_derivedNeighborhood_space (A := M) Subset.rfl hLM] at hxR
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hxR
  have hxsD : x ∈ (dualCell (barycentricSubdivision M) {s.centroid ℝ id}
      (singleton_centroid_mem_barycentricSubdivision M hs.1)).space := by
    rwa [derivedNeighborhoodCell_eq_dualCell M hs.1] at hxs
  have hcsF := mem_faces_of_dualCell_inter_subcomplex
    (barycentricSubdivision M) (barycentricSubdivision F)
    (barycentricSubdivision_faces_subset hFM)
    (singleton_centroid_mem_barycentricSubdivision M hs.1) hxsD
    ((barycentricSubdivision_isSubdivision F).space_eq.symm ▸ hxF)
  obtain ⟨t, ht, htc⟩ := exists_eq_centroid_of_singleton_mem_barycentricSubdivision F hcsF
  have hts := injOn_faces_of_mem_openSimplex M
    (centroid_mem_openSimplex_of_mem_faces M) (hFM ht) hs.1 htc
  have hsF : s ∈ F.faces := hts ▸ ht
  have hxcell : x ∈ (derivedNeighborhoodCell F s).space := by
    rw [← derivedNeighborhoodCell_inter_subcomplex M F hFM hsF]
    exact ⟨hxs, hxF⟩
  have hxR' : x ∈ closure (F.space \ (derivedNeighborhood F L).space) := by
    rw [closure_space_sdiff_derivedNeighborhood_space hFM hLM]
    exact mem_iUnion₂.mpr ⟨s, ⟨hsF, hs.2⟩, hxcell⟩
  have hdiff : F.space \ (derivedNeighborhood F L).space =
      F.space \ (derivedNeighborhood M L).space := by
    rw [← derivedNeighborhood_space_inter_subcomplex M F L hFM]
    ext y
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rwa [hdiff] at hxR'

variable [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_graphDualCell_inter_surface
    (M F L : Geometry.SimplicialComplex ℝ E) [Finite F.faces]
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    (hFM : F.faces ⊆ M.faces) (hLM : L.faces ⊆ M.faces)
    (hcard : ∀ e ∈ L.faces, e.card ≤ 2) {v : E}
    (hvF : {v} ∈ F.faces) (hvL : {v} ∈ L.faces) :
    IsPLBall 2 ((graphDualCell M L v).space ∩ F.space) := by
  rw [graphDualCell_space_inter_subcomplex_restrict M F L hFM hLM hvF]
  exact hF.isPLBall_graphDualCell_two F (restrict L F.space)
    (fun e he => ((mem_restrict_faces_iff_of_faces_subset M L F hLM hFM).mp he).2)
    (fun e he => hcard e he.1) ⟨hvL, F.convexHull_subset_space hvF⟩

open Classical in
theorem frontier_graphDualCell_inter_surface_subset_boundary
    (M F L : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    (hFM : F.faces ⊆ M.faces) (hLM : L.faces ⊆ M.faces)
    (hcard : ∀ e ∈ L.faces, e.card ≤ 2) (hFint : F.space ⊆ interior M.space)
    {v : E} (hvF : {v} ∈ F.faces) (hvL : {v} ∈ L.faces) :
    frontier (graphDualCell M L v).space ∩ F.space ⊆
      (boundaryComplex 2 (graphDualCell F (restrict L F.space) v)).space := by
  let G := restrict L F.space
  let B := graphDualCell F G v
  let _ : Finite F.faces := ((Set.toFinite M.faces).subset hFM).to_subtype
  let _ : Finite B.faces := (graphDualCell_faces_finite F G v).to_subtype
  let _ : Finite (graphDualCell M L v).faces :=
    (graphDualCell_faces_finite M L v).to_subtype
  have hGF : G.faces ⊆ F.faces := fun e he =>
    ((mem_restrict_faces_iff_of_faces_subset M L F hLM hFM).mp he).2
  have hGcard : ∀ e ∈ G.faces, e.card ≤ 2 := fun e he => hcard e he.1
  have hvG : {v} ∈ G.faces := ⟨hvL, F.convexHull_subset_space hvF⟩
  have hB : IsPLBall 2 B.space := hF.isPLBall_graphDualCell_two F G hGF hGcard hvG
  have hBF : B.space ⊆ F.space :=
    (graphDualCell_space_subset F G v).trans (derivedNeighborhood_space_subset F G)
  have htrace : (graphDualCell M L v).space ∩ F.space = B.space :=
    graphDualCell_space_inter_subcomplex_restrict M F L hFM hLM hvF
  rintro x ⟨hxFr, hxF⟩
  have hxC : x ∈ (graphDualCell M L v).space :=
    (SimplicialComplex.isCompact_geometricSpace _).isClosed.frontier_subset hxFr
  have hxB : x ∈ B.space := htrace ▸ ⟨hxC, hxF⟩
  by_cases hxD : x ∈ ⋃ e : {e : Finset E // e ∈ L.faces ∧ e.card = 2},
      (splittingDisk M e.1 (hLM e.2.1)).space
  · obtain ⟨e, hxe⟩ := mem_iUnion.mp hxD
    have heF : e.1 ∈ F.faces := mem_faces_of_dualCell_inter_subcomplex M F hFM
      (hLM e.2.1) (splittingDisk_space_subset_dualCell M (hLM e.2.1) hxe) hxF
    have heG : e.1 ∈ G.faces := ⟨e.2.1, F.convexHull_subset_space heF⟩
    have hve : v ∈ e.1 := mem_of_graphDualCell_inter_splittingDisk_nonempty M L
      (hLM hvL) (hLM e.2.1) ⟨x, hxC, hxe⟩
    obtain ⟨w, hwe, hwv⟩ := Finset.exists_mem_ne
      (show 1 < e.1.card by rw [e.2.2]; norm_num) v
    have hwG : {w} ∈ G.faces := G.down_closed heG
      (Finset.singleton_subset_iff.mpr hwe) (Finset.singleton_nonempty w)
    have hsplit : x ∈ (splittingDisk F e.1 heF).space := by
      rw [← splittingDisk_space_inter_subcomplex M F hFM heF]
      exact ⟨hxe, hxF⟩
    have hinter : B.space ∩ (graphDualCell F G w).space =
        (splittingDisk F e.1 heF).space :=
      graphDualCell_space_inter_of_mem F G hGF hGcard heG hve hwe hwv.symm
    have hI : IsPLBall 1 (B.space ∩ (graphDualCell F G w).space) := by
      rw [hinter]
      exact hF.isPLBall_splittingDisk F heF e.2.2 (by norm_num : 1 ≤ 1)
    exact hF.inter_subset_boundaryComplex_of_isPLBall B hB hBF
      (hF.isPLBall_graphDualCell_two F G hGF hGcard hwG)
      ((graphDualCell_space_subset F G w).trans (derivedNeighborhood_space_subset F G))
      hI (hinter.symm ▸ hsplit)
  · have hxN := frontier_graphDualCell_sdiff_splittingDisk_subset M L hLM hcard hvL
      ⟨hxFr, hxD⟩
    have hxR := frontier_derivedNeighborhood_inter_subcomplex_subset_closure_sdiff
      M F L hFM hLM hFint ⟨hxN, hxF⟩
    have hrem : F.space \ (derivedNeighborhood M L).space ⊆ F.space \ B.space := by
      rintro y ⟨hyF, hyN⟩
      exact ⟨hyF, fun hyB => hyN (graphDualCell_space_subset M L v
        (htrace.symm ▸ hyB).1)⟩
    have hBsub : B.faces ⊆ (secondDerived F).faces :=
      (graphDualCell_faces_subset F G v).trans (derivedNeighborhood_faces_subset F G)
    apply inter_closure_sdiff_space_subset_boundaryComplex (secondDerived F) B
      hF.secondDerived hB.isCombinatorialManifoldWithBoundary hBsub
    rw [(secondDerived_isSubdivision F).space_eq]
    exact ⟨hxB, closure_mono hrem hxR⟩

open Classical in
theorem boundary_graphDualCell_surface_subset_boundary_union_frontier
    (M F L : Geometry.SimplicialComplex ℝ E) [Finite F.faces]
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    (hFM : F.faces ⊆ M.faces) (hLM : L.faces ⊆ M.faces)
    (hcard : ∀ e ∈ L.faces, e.card ≤ 2) {v : E}
    (hvF : {v} ∈ F.faces) (hvL : {v} ∈ L.faces) :
    (boundaryComplex 2 (graphDualCell F (restrict L F.space) v)).space ⊆
      (boundaryComplex 2 F).space ∪ frontier (graphDualCell M L v).space := by
  let G := restrict L F.space
  let B := graphDualCell F G v
  let _ : Finite B.faces := (graphDualCell_faces_finite F G v).to_subtype
  have hGF : G.faces ⊆ F.faces := fun e he =>
    ((mem_restrict_faces_iff_of_faces_subset M L F hLM hFM).mp he).2
  have hGcard : ∀ e ∈ G.faces, e.card ≤ 2 := fun e he => hcard e he.1
  have hvG : {v} ∈ G.faces := ⟨hvL, F.convexHull_subset_space hvF⟩
  have hB : IsPLBall 2 B.space := hF.isPLBall_graphDualCell_two F G hGF hGcard hvG
  have htrace : (graphDualCell M L v).space ∩ F.space = B.space :=
    graphDualCell_space_inter_subcomplex_restrict M F L hFM hLM hvF
  have hBsub : B.faces ⊆ (secondDerived F).faces :=
    (graphDualCell_faces_subset F G v).trans (derivedNeighborhood_faces_subset F G)
  have hcover := boundaryComplex_space_subset_boundary_union_closure_sdiff
    (secondDerived F) B hF.secondDerived hB.isCombinatorialManifoldWithBoundary hBsub
  rw [boundaryComplex_space_of_isSubdivision F (secondDerived F) hF
    (secondDerived_isSubdivision F), (secondDerived_isSubdivision F).space_eq] at hcover
  intro x hx
  rcases hcover hx with hxF | hxR
  · exact Or.inl hxF
  · right
    have hxB := boundaryComplex_space_subset 2 B hx
    have hxC : x ∈ (graphDualCell M L v).space := (htrace.symm ▸ hxB).1
    refine ⟨subset_closure hxC, ?_⟩
    have hrem : F.space \ B.space ⊆ (graphDualCell M L v).spaceᶜ := by
      rintro y ⟨hyF, hyB⟩ hyC
      exact hyB (htrace ▸ ⟨hyC, hyF⟩)
    have h := closure_mono hrem hxR
    rwa [closure_compl] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end GraphDualCellSurfaceTrace

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem centroid_mem_frontier_graphDualCell_of_edge
    (M L : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hLM : L.faces ⊆ M.faces)
    (hcard : ∀ e ∈ L.faces, e.card ≤ 2) {e : Finset E3}
    (he : e ∈ L.faces) (hec : e.card = 2) {v : E3} (hve : v ∈ e) :
    e.centroid ℝ id ∈ frontier (graphDualCell M L v).space := by
  obtain ⟨w, hwe, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) v
  have hwL : {w} ∈ L.faces := L.down_closed he
    (Finset.singleton_subset_iff.mpr hwe) (Finset.singleton_nonempty w)
  have hinter := graphDualCell_space_inter_of_mem M L hLM hcard he hve hwe hwv.symm
  have hI : IsPLBall 2 ((graphDualCell M L v).space ∩ (graphDualCell M L w).space) := by
    rw [hinter]
    exact hM.isPLBall_splittingDisk M (hLM he) hec (by norm_num : 1 ≤ 2)
  exact (hM.isPLBall_graphDualCell M L hLM hcard hwL).inter_subset_frontier_of_isPLBall
    hI (by decide) (hinter.symm ▸ centroid_mem_splittingDisk_space M (hLM he))

open Classical in
theorem isBridgeDisk_graphDualCell
    (M L F : Geometry.SimplicialComplex ℝ E3) [Finite M.faces] [Finite F.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hLM : L.faces ⊆ M.faces) (hLdim : ∀ e ∈ L.faces, e.card ≤ 2)
    (hFM : F.faces ⊆ M.faces) (hF : IsPLBall 2 F.space)
    (hFint : F.space ⊆ interior M.space)
    (hJL : (boundaryComplex 2 F).faces ⊆ L.faces)
    {u v w : E3} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (h0 : ({u, v} : Finset E3) ∈ (boundaryComplex 2 F).faces)
    (h1 : ({v, w} : Finset E3) ∈ (boundaryComplex 2 F).faces) :
    IsBridgeDisk (graphDualCell M L v).space
      ((boundaryComplex 2 F).space ∩ (graphDualCell M L v).space)
      (F.space ∩ (graphDualCell M L v).space)
      (({u, v} : Finset E3).centroid ℝ id)
      (({v, w} : Finset E3).centroid ℝ id) := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  have hboundary : @boundaryComplex E3 _ _ dNative 2 F = boundaryComplex 2 F :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 2 F)
      (Subsingleton.elim _ _)
  have hpair (a b : E3) :
      @insert E3 (Finset E3) (@Finset.instInsert E3 dNative) a {b} = ({a, b} : Finset E3) :=
    congrArg (fun d : DecidableEq E3 => @insert E3 (Finset E3) (@Finset.instInsert E3 d) a {b})
      (Subsingleton.elim _ _)
  rw [hboundary] at hJL h0 h1 ⊢
  rw [hpair u v] at h0 ⊢
  rw [hpair v w] at h1 ⊢
  let H := boundaryComplex 2 F
  let G := restrict L F.space
  have hH : IsCombinatorialManifold 1 H :=
    isCombinatorialManifold_boundaryComplex F hF.isCombinatorialManifoldWithBoundary
  have hHF : H.faces ⊆ F.faces := boundaryComplex_faces_subset 2 F
  have hHM : H.faces ⊆ M.faces := hHF.trans hFM
  have hvH : {v} ∈ H.faces := H.down_closed h0 (by simp) (Finset.singleton_nonempty v)
  have hvF := hHF hvH
  have hvL := hJL hvH
  let A := dualCell H {v} hvH
  let B := graphDualCell F G v
  let _ : Finite H.faces := (boundaryComplex_faces_finite 2 F).to_subtype
  let _ : Finite A.faces := (dualCell_faces_finite H hvH).to_subtype
  let _ : Finite B.faces := (graphDualCell_faces_finite F G v).to_subtype
  have hGF : G.faces ⊆ F.faces := fun e he =>
    ((mem_restrict_faces_iff_of_faces_subset M L F hLM hFM).mp he).2
  have hGdim : ∀ e ∈ G.faces, e.card ≤ 2 := fun e he => hLdim e he.1
  have hvG : {v} ∈ G.faces := ⟨hvL, F.convexHull_subset_space hvF⟩
  have hB : IsPLBall 2 B.space :=
    hF.isCombinatorialManifoldWithBoundary.isPLBall_graphDualCell_two F G hGF hGdim hvG
  have hA : IsPLBall 1 A.space :=
    hH.isPLBall_dualCell H hvH (k := 0) (Finset.card_singleton _) (by omega)
  have htrace : (graphDualCell M L v).space ∩ F.space = B.space :=
    graphDualCell_space_inter_subcomplex_restrict M F L hFM hLM hvF
  have hcurve : (graphDualCell M L v).space ∩ H.space = A.space :=
    graphDualCell_inter_subcomplex_eq_dualCell M H L hHM hLM hJL hvH
  have hBdA : (boundaryComplex 1 A).space =
      {({u, v} : Finset E3).centroid ℝ id, ({v, w} : Finset E3).centroid ℝ id} :=
    boundary_dualCell_vertex_eq_pair H hH hvH huv hvw huw h0 h1
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_isPLHomeomorphOn_Icc_with_boundary_endpoints A hA hBdA
  have hBC : B.space ⊆ (graphDualCell M L v).space := htrace.symm.subset.trans inter_subset_left
  have hBF : B.space ⊆ F.space := htrace.symm.subset.trans inter_subset_right
  have hBsub : B.faces ⊆ (secondDerived F).faces :=
    (graphDualCell_faces_subset F G v).trans (derivedNeighborhood_faces_subset F G)
  have hAB : A.space ⊆ (boundaryComplex 2 B).space := by
    intro x hx
    obtain ⟨hxC, hxH⟩ := hcurve.symm.subset hx
    have hxF := boundaryComplex_space_subset 2 F hxH
    have hxB : x ∈ B.space := htrace ▸ ⟨hxC, hxF⟩
    have hxFB : x ∈ (boundaryComplex 2 (secondDerived F)).space := by
      rw [boundaryComplex_space_of_isSubdivision F (secondDerived F)
        hF.isCombinatorialManifoldWithBoundary (secondDerived_isSubdivision F)]
      exact hxH
    exact inter_boundaryComplex_space_subset (secondDerived F) B
      hF.isCombinatorialManifoldWithBoundary.secondDerived
      hB.isCombinatorialManifoldWithBoundary hBsub ⟨hxB, hxFB⟩
  have hfront : B.space ∩ frontier (graphDualCell M L v).space ⊆
      (boundaryComplex 2 B).space := fun x hx =>
    frontier_graphDualCell_inter_surface_subset_boundary M F L
      hF.isCombinatorialManifoldWithBoundary hFM hLM hLdim hFint hvF hvL ⟨hx.2, hBF hx.1⟩
  have hcover : (boundaryComplex 2 B).space ⊆
      A.space ∪ frontier (graphDualCell M L v).space := by
    intro x hx
    rcases boundary_graphDualCell_surface_subset_boundary_union_frontier M F L
      hF.isCombinatorialManifoldWithBoundary hFM hLM hLdim hvF hvL hx with hxH | hxFr
    · exact Or.inl (hcurve ▸ ⟨hBC (boundaryComplex_space_subset 2 B hx), hxH⟩)
    · exact Or.inr hxFr
  have hends : A.space ∩ frontier (graphDualCell M L v).space = {γ 0, γ 1} := by
    rw [hγ0, hγ1]
    apply Subset.antisymm
    · rintro x ⟨hxA, hxFr⟩
      apply hBdA.subset
      exact frontier_graphDualCell_inter_curve_subset_boundary M H L hH hHM hLM hJL hLdim
        ((boundaryComplex_space_subset 2 F).trans hFint) hvH
        ⟨hxFr, (hcurve.symm.subset hxA).2⟩
    · intro x hx
      have hxA := boundaryComplex_space_subset 1 A (hBdA.symm.subset hx)
      refine ⟨hxA, ?_⟩
      rcases hx with rfl | hx
      · exact centroid_mem_frontier_graphDualCell_of_edge M L hM hLM hLdim (hJL h0)
          (Finset.card_pair huv) (v := v) (by simp)
      · rcases mem_singleton_iff.mp hx with rfl
        exact centroid_mem_frontier_graphDualCell_of_edge M L hM hLM hLdim (hJL h1)
          (Finset.card_pair hvw) (v := v) (by simp)
  have hbridge := exists_isBridgeDisk_of_boundary_cover B hB hBC hγ hAB hfront hcover hends
  rw [hγ0, hγ1] at hbridge
  change IsBridgeDisk (graphDualCell M L v).space
    (H.space ∩ (graphDualCell M L v).space) (F.space ∩ (graphDualCell M L v).space) _ _
  rw [inter_comm H.space, hcurve, inter_comm F.space, htrace]
  exact hbridge

end DifferentialGeometry.Topology.PiecewiseLinear
