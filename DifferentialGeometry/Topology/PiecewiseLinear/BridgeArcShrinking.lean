/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryArcRibbon
public import DifferentialGeometry.Topology.PiecewiseLinear.TriangleBoundaryMove
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
public import DifferentialGeometry.Topology.PiecewiseLinear.RelativeFreeDiskCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCover
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryOfBall
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeDisk

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem boundary_inter_disk_complement_eq
    (K A L : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite A.faces] [Finite L.faces]
    (hK : IsPLBall 2 K.space) (hA : IsPLBall 2 A.space) (hL : IsPLBall 2 L.space)
    (hAK : A.space ⊆ K.space)
    (htrace : IsPLBall 1 (A.space ∩ (boundaryComplex 2 K).space))
    (hLspace : L.space = closure (K.space \ A.space)) :
    (boundaryComplex 2 K).space ∩ L.space =
      closure ((boundaryComplex 2 K).space \ A.space) := by
  let S := A.space ∩ (boundaryComplex 2 K).space
  let P := closure ((boundaryComplex 2 K).space \ A.space)
  let Q := closure ((boundaryComplex 2 A).space \ (boundaryComplex 2 K).space)
  have hKS := isPLSphere_boundaryComplex_space_of_isPLBall K hK
  have hAS := isPLSphere_boundaryComplex_space_of_isPLBall A hA
  have hSA : S ⊆ (boundaryComplex 2 A).space :=
    inter_boundaryComplex_space_subset_of_subset K A hK.isCombinatorialManifoldWithBoundary
      hA.isCombinatorialManifoldWithBoundary hAK
  obtain ⟨γ, hγ⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one htrace
  have hdiffK : (boundaryComplex 2 K).space \ A.space =
      (boundaryComplex 2 K).space \ S := by
    ext x
    simp only [S, mem_sdiff, mem_inter_iff]
    tauto
  have hdiffA : (boundaryComplex 2 A).space \ (boundaryComplex 2 K).space =
      (boundaryComplex 2 A).space \ S := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      exact ⟨hx, fun hxS => hxK hxS.2⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨hx, fun hxK => hxS ⟨boundaryComplex_space_subset 2 A hx, hxK⟩⟩
  have hSP : S ∩ P = {γ 0, γ 1} := by
    change S ∩ closure ((boundaryComplex 2 K).space \ A.space) = _
    rw [hdiffK]
    exact IsPLSphere.inter_closure_sdiff_eq_pair_of_Icc hKS hγ inter_subset_right
  have hSQ : S ∩ Q = {γ 0, γ 1} := by
    change S ∩ closure ((boundaryComplex 2 A).space \ (boundaryComplex 2 K).space) = _
    rw [hdiffA]
    exact IsPLSphere.inter_closure_sdiff_eq_pair_of_Icc hAS hγ hSA
  have hQsub : Q ⊆ A.space :=
    (closure_minimal sdiff_subset hAS.isPolyhedron.isClosed).trans
      (boundaryComplex_space_subset 2 A)
  have hLsub : L.space ⊆ K.space := by
    rw [hLspace]
    exact closure_minimal sdiff_subset hK.isPolyhedron.isClosed
  have hbdL : (boundaryComplex 2 L).space = P ∪ Q :=
    boundaryComplex_space_of_closure_sdiff K A L hK.isCombinatorialManifoldWithBoundary
      hA.isCombinatorialManifoldWithBoundary hAK hL.isCombinatorialManifoldWithBoundary hLspace
  apply Subset.antisymm
  · intro x hx
    have hxL : x ∈ (boundaryComplex 2 L).space :=
      inter_boundaryComplex_space_subset_of_subset K L hK.isCombinatorialManifoldWithBoundary
        hL.isCombinatorialManifoldWithBoundary hLsub ⟨hx.2, hx.1⟩
    rcases hbdL.subset hxL with hxP | hxQ
    · exact hxP
    · exact (hSP.symm.subset (hSQ.subset ⟨⟨hQsub hxQ, hx.1⟩, hxQ⟩)).2
  · intro x hx
    refine ⟨closure_minimal sdiff_subset hKS.isPolyhedron.isClosed hx, ?_⟩
    rw [hLspace]
    exact closure_mono (sdiff_subset_sdiff_left (boundaryComplex_space_subset 2 K)) hx

end

section
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsFreeDiskCellDeletion.triangle_data
    {D : Set E} {P Q : Geometry.SimplicialComplex ℝ E × Finset (Set E)}
    (h : IsFreeDiskCellDeletion D P Q)
    (htriangles : ∀ C ∈ P.2, ∃ t ∈ P.1.faces, t.card = 3 ∧
      C = convexHull ℝ (t : Set E)) :
    IsPLDiskDecomposition Q.1 Q.2 ∧
      (∀ C ∈ Q.2, ∃ t ∈ Q.1.faces, t.card = 3 ∧ C = convexHull ℝ (t : Set E)) ∧
      ∃ t ∈ P.1.faces, t.card = 3 ∧ ¬convexHull ℝ (t : Set E) ⊆ D ∧
        IsPLBall 1 (convexHull ℝ (t : Set E) ∩ (boundaryComplex 2 P.1).space) ∧
        Q.1.space = closure (P.1.space \ convexHull ℝ (t : Set E)) := by
  obtain ⟨hP, C, hC, hnot, hfree, hcomplex, hcells⟩ := h
  have hQ := hP.erase_of_isFreeDiskCell hC hfree
  have hcover := hP.closure_sdiff_cell_eq_biUnion_erase hC
  have hspace : (restrict P.1 (closure (P.1.space \ C))).space =
      closure (P.1.space \ C) := hQ.space_eq.trans hcover.symm
  have hremaining : ∀ F ∈ P.2.erase C, ∃ t ∈
      (restrict P.1 (closure (P.1.space \ C))).faces,
      t.card = 3 ∧ F = convexHull ℝ (t : Set E) := by
    intro F hF
    obtain ⟨t, ht, hcard, rfl⟩ := htriangles F (Finset.mem_of_mem_erase hF)
    refine ⟨t, ⟨ht, ?_⟩, hcard, rfl⟩
    rw [hcover]
    exact subset_iUnion_of_subset _ (subset_iUnion_of_subset hF Subset.rfl)
  obtain ⟨t, ht, hcard, rfl⟩ := htriangles C hC
  refine ⟨by simpa only [hcomplex, hcells] using hQ,
    by simpa only [hcomplex, hcells] using hremaining, t, ht, hcard, hnot, ?_, ?_⟩
  · exact (hP.isFreeDiskCell_iff_isPLBall_inter_boundaryComplex hC).mp hfree
  · exact hcomplex ▸ hspace

open Classical in
theorem IsPLBall.exists_triangular_deletion_sequence_to_subdisk
    {B D : Set E} (hB : IsPLBall 2 B) (hD : IsPLBall 2 D) (hDB : D ⊆ B) :
    ∃ (K L : Geometry.SimplicialComplex ℝ E) (cells subcells cs : Finset (Set E)),
      K.faces.Finite ∧ K.space = B ∧
      (∀ C ∈ cells, ∃ t ∈ K.faces, t.card = 3 ∧ C = convexHull ℝ (t : Set E)) ∧
      IsPLDiskDecomposition K cells ∧
      subcells ⊆ cells ∧ D = ⋃ C ∈ subcells, C ∧
      IsPLDiskDecomposition L cs ∧ L.space = D ∧ subcells ⊆ cs ∧ cs ⊆ cells ∧
      Relation.ReflTransGen (IsFreeDiskCellDeletion D) (K, cells) (L, cs) := by
  obtain ⟨R₀, hR₀fin, hR₀B⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  obtain ⟨R, hRR₀, hRfin, hRD⟩ := exists_isSubdivision_restrict_space R₀
    hD.isPolyhedron (hDB.trans hR₀B.symm.subset)
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite (restrict R D).faces := (restrict_faces_finite R D).to_subtype
  have hRB : R.space = B := hRR₀.space_eq.trans hR₀B
  have hRball : IsPLBall 2 R.space := hRB.symm ▸ hB
  have hRDball : IsPLBall 2 (restrict R D).space := hRD.symm ▸ hD
  let ts := hRfin.toFinset.filter (fun t => t.card = 3)
  let cells := ts.image (fun t : Finset E => convexHull ℝ (t : Set E))
  let subcells := cells.filter (fun C => C ⊆ D)
  have htmem (t : Finset E) : t ∈ ts ↔ t ∈ R.faces ∧ t.card = 3 := by
    simp only [ts, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hcells (C : Set E) : C ∈ cells ↔
      ∃ t ∈ R.faces, t.card = 3 ∧ C = convexHull ℝ (t : Set E) := by
    simp only [cells, Finset.mem_image, htmem]
    aesop
  have hcellball (C : Set E) (hC : C ∈ cells) : IsPLBall 2 C := by
    obtain ⟨t, ht, hcard, rfl⟩ := (hcells C).mp hC
    exact isPLBall_convexHull_of_affineIndependent t (R.indep ht) hcard
  have hcover : B = ⋃ C ∈ cells, C := by
    rw [← hRB]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hx
      obtain ⟨t, ht, hst, hcard⟩ := exists_face_superset_card_eq_of_isPLBall R hRball hs
      exact mem_iUnion₂.mpr ⟨_, (hcells _).mpr ⟨t, ht, hcard, rfl⟩,
        convexHull_mono (Finset.coe_subset.mpr hst) hxs⟩
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      obtain ⟨t, ht, _, rfl⟩ := (hcells C).mp hC
      exact R.convexHull_subset_space ht hxC
  have hDcover : D = ⋃ C ∈ subcells, C := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := (restrict R D).mem_space_iff.mp (hRD.symm ▸ hx)
      obtain ⟨t, ht, hst, hcard⟩ :=
        exists_face_superset_card_eq_of_isPLBall (restrict R D) hRDball hs
      refine mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr
        ⟨(hcells _).mpr ⟨t, ht.1, hcard, rfl⟩, ht.2⟩, ?_⟩
      exact convexHull_mono (Finset.coe_subset.mpr hst) hxs
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hC).2 hxC
  have hinter (C : Set E) (hC : C ∈ cells) (F : Set E) (hF : F ∈ cells)
      (hCF : C ≠ F) (hmeet : (C ∩ F).Nonempty) :
      IsPLBall 0 (C ∩ F) ∨ IsPLBall 1 (C ∩ F) := by
    obtain ⟨t, ht, htcard, rfl⟩ := (hcells C).mp hC
    obtain ⟨u, hu, hucard, rfl⟩ := (hcells F).mp hF
    rw [R.convexHull_inter_convexHull ht hu, ← Finset.coe_inter] at hmeet ⊢
    have htu : t ≠ u := fun h => hCF (h ▸ rfl)
    have hlt : (t ∩ u).card < t.card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.inter_subset_left, ?_⟩
      intro heq
      have hsub : t ⊆ u := heq ▸ Finset.inter_subset_right
      exact htu (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hpos : 0 < (t ∩ u).card := by
      apply Finset.card_pos.mpr
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty,
        convexHull_empty] at hmeet
      exact Set.not_nonempty_empty hmeet
    have hind := affineIndependent_of_subset (τ := t ∩ u) (R.indep ht)
      Finset.inter_subset_left
    rcases (show (t ∩ u).card = 1 ∨ (t ∩ u).card = 2 by omega) with hc | hc
    · exact Or.inl (isPLBall_convexHull_of_affineIndependent _ hind hc)
    · exact Or.inr (isPLBall_convexHull_of_affineIndependent _ hind hc)
  obtain ⟨K, _, hKB, hK⟩ :=
    exists_isPLDiskDecomposition_of_cover hB cells hcellball hcover hinter
  have hKR : IsPLHomeomorphOn (id : E → E) K.space R.space := by
    rw [hKB, hRB]
    exact hB.isPolyhedron.isPLHomeomorphOn_id
  have hcellR (C : Set E) (hC : C ∈ cells) : (restrict R (id '' C)).space = id '' C := by
    rw [image_id]
    obtain ⟨t, ht, _, rfl⟩ := (hcells C).mp hC
    exact restrict_convexHull_space ht
  have hR : IsPLDiskDecomposition R cells := by
    simpa only [image_id, Finset.image_id'] using hK.image hRfin hKR hcellR
  have hsub : subcells ⊆ cells := Finset.filter_subset _ _
  obtain ⟨L, cs, hL, hLD, hsubcs, hcscells, hsequence⟩ :=
    hR.exists_free_disk_cell_deletion_sequence hsub hD hDcover
  exact ⟨R, L, cells, subcells, cs, hRfin, hRB, fun C hC => (hcells C).mp hC,
    hR, hsub, hDcover, hL, hLD, hsubcs, hcscells, hsequence⟩

end

section
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLHomeomorphOn_disk_boundary_two_edge_deletion
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall 2 K.space) (hL : IsPLBall 2 L.space)
    {a b c : E} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ht : ({c, a, b} : Finset E) ∈ K.faces)
    (htrace : (boundaryComplex 2 K).space ∩ convexHull ℝ ({c, a, b} : Set E) =
      segment ℝ a c ∪ segment ℝ c b)
    (hLspace : L.space = closure (K.space \ convexHull ℝ ({c, a, b} : Set E)))
    {C : Set E} (hC : IsPolyhedron C)
    (htri : convexHull ℝ ({c, a, b} : Set E) \ {a, b} ⊆ interior C) :
    ∃ e : E ≃ₜ E, IsPLHomeomorphOn e univ univ ∧ EqOn e id Cᶜ ∧
      EqOn e id (frontier C) ∧ e '' C = C ∧
      e '' (boundaryComplex 2 K).space = (boundaryComplex 2 L).space := by
  let T : Finset E := {c, a, b}
  have hind : AffineIndependent ℝ ((↑) : T → E) := K.indep ht
  have hc : c ∉ ({a, b} : Finset E) := by simpa using And.intro hca hcb
  have ha : a ∉ ({b} : Finset E) := by simpa using hab
  have hb : b ∉ ({a} : Finset E) := by simpa using hab.symm
  have hcard : T.card = 3 := by simp [T, hc, hab]
  let A := simplexComplex T hind
  let _ : Finite A.faces := (simplexComplex_faces_finite T hind).to_subtype
  let _ : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hAspace : A.space = convexHull ℝ ({c, a, b} : Set E) := by
    simpa only [T, Finset.coe_insert, Finset.coe_pair, Finset.coe_singleton] using
      simplexComplex_space T hind (Finset.insert_nonempty c _)
  have hAball : IsPLBall 2 A.space := by
    rw [show A.space = convexHull ℝ (T : Set E) from
      simplexComplex_space T hind (Finset.insert_nonempty c _)]
    exact isPLBall_convexHull_of_affineIndependent T hind hcard
  have hAsub : A.space ⊆ K.space := by
    rw [show A.space = convexHull ℝ (T : Set E) from
      simplexComplex_space T hind (Finset.insert_nonempty c _)]
    exact K.convexHull_subset_space ht
  have hAbd : (boundaryComplex 2 A).space = (simplexBoundary T hind).space := by
    rw [show A = simplexComplex T hind from rfl, boundaryComplex_simplexComplex hind hcard]
  obtain ⟨u, hu, _, _, _, hua, hub, humove⟩ :=
    exists_isPLHomeomorphOn_segment_triangle_move hab hca hcb hind hC htri
  have huArc : IsPLHomeomorphOn u (segment ℝ a b)
      (segment ℝ a c ∪ segment ℝ c b) := by
    rw [← humove]
    exact hu.restrict (isPLBall_segment hab).isPolyhedron (subset_univ _)
  have hγ := (isPLHomeomorphOn_lineMap_Icc_segment hab).trans huArc
  let R := closure ((boundaryComplex 2 K).space \ A.space)
  have hRsub : R ⊆ (boundaryComplex 2 K).space :=
    closure_minimal sdiff_subset (isPolyhedron_space (boundaryComplex 2 K)).isClosed
  have hdiff : (boundaryComplex 2 K).space \ A.space =
      (boundaryComplex 2 K).space \ (segment ℝ a c ∪ segment ℝ c b) := by
    rw [hAspace]
    ext x
    have h := Set.ext_iff.mp htrace x
    simp only [mem_sdiff, mem_inter_iff] at h ⊢
    tauto
  have hsegsub : segment ℝ a c ∪ segment ℝ c b ⊆ (boundaryComplex 2 K).space :=
    htrace.symm.subset.trans inter_subset_left
  have hends : (segment ℝ a c ∪ segment ℝ c b) ∩ R = {a, b} := by
    change (segment ℝ a c ∪ segment ℝ c b) ∩
      closure ((boundaryComplex 2 K).space \ A.space) = _
    rw [hdiff]
    simpa only [Function.comp_apply, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, hua, hub] using
      IsPLSphere.inter_closure_sdiff_eq_pair_of_Icc
        (isPLSphere_boundaryComplex_space_of_isPLBall K hK) hγ hsegsub
  have hmeet : convexHull ℝ ({c, a, b} : Set E) ∩ R ⊆ {a, b} := by
    intro x hx
    exact hends.subset ⟨htrace.subset ⟨hRsub hx.2, hx.1⟩, hx.2⟩
  have hR : IsPolyhedron R :=
    (isPolyhedron_space (boundaryComplex 2 K)).closure_sdiff hAball.isPolyhedron
  obtain ⟨e, he, hfix, hfront, hfixR, himageC, _, _, hmove⟩ :=
    exists_isPLHomeomorphOn_segment_triangle_move_fixed_on hab hca hcb hind hC hR htri hmeet
  have hcover : (boundaryComplex 2 K).space = R ∪ (segment ℝ a c ∪ segment ℝ c b) := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxA : x ∈ A.space
      · exact Or.inr (htrace.subset ⟨hx, hAspace ▸ hxA⟩)
      · exact Or.inl (subset_closure ⟨hx, hxA⟩)
    · exact union_subset hRsub hsegsub
  have hAdiff : (boundaryComplex 2 A).space \ (boundaryComplex 2 K).space =
      (boundaryComplex 2 A).space \ (segment ℝ a c ∪ segment ℝ c b) := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      exact ⟨hx, fun hxseg => hxK (hsegsub hxseg)⟩
    · rintro ⟨hx, hxseg⟩
      exact ⟨hx, fun hxK => hxseg (htrace.subset
        ⟨hxK, hAspace ▸ boundaryComplex_space_subset 2 A hx⟩)⟩
  have hcomplement0 : closure ((boundaryComplex 2 A).space \ segment ℝ a b) =
      segment ℝ a c ∪ segment ℝ c b := by
    rw [hAbd]
    have herase : ({a, b} : Finset E).erase b = {a} := by
      rw [Finset.pair_comm a b, Finset.erase_insert hb]
    simpa only [T, Finset.coe_pair, convexHull_pair, Finset.mem_insert,
      Finset.mem_singleton, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
      Finset.erase_insert ha, herase, Finset.coe_insert, Finset.coe_singleton,
      segment_symm ℝ c a, union_comm] using
      closure_simplexBoundary_sdiff_face ({a, b} : Finset E) (Finset.insert_nonempty a _)
        hc hind
  have hsegA : segment ℝ a b ⊆ (boundaryComplex 2 A).space := by
    rw [hAbd]
    have hedge : ({a, b} : Finset E) ∈ (simplexBoundary T hind).faces := by
      refine ⟨Finset.subset_insert _ _, Finset.insert_nonempty _ _, ?_⟩
      intro heq
      exact hc (heq.symm ▸ Finset.mem_insert_self c ({a, b} : Finset E))
    simpa only [Finset.coe_pair, convexHull_pair] using
      (simplexBoundary T hind).convexHull_subset_space hedge
  have hAends : segment ℝ a b ∩ (segment ℝ a c ∪ segment ℝ c b) = {a, b} := by
    rw [← hcomplement0]
    simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      IsPLSphere.inter_closure_sdiff_eq_pair_of_Icc
        (isPLSphere_boundaryComplex_space_of_isPLBall A hAball)
        (isPLHomeomorphOn_lineMap_Icc_segment hab) hsegA
  have hAcovers : (boundaryComplex 2 A).space =
      segment ℝ a b ∪ (segment ℝ a c ∪ segment ℝ c b) := by
    rw [← hcomplement0]
    apply Subset.antisymm
    · intro x hx
      by_cases hxseg : x ∈ segment ℝ a b
      · exact Or.inl hxseg
      · exact Or.inr (subset_closure ⟨hx, hxseg⟩)
    · exact union_subset hsegA (closure_minimal sdiff_subset
        (isPLSphere_boundaryComplex_space_of_isPLBall A hAball).isPolyhedron.isClosed)
  have hcomplement : closure ((boundaryComplex 2 A).space \
      (segment ℝ a c ∪ segment ℝ c b)) = segment ℝ a b := by
    have hdiffA : (boundaryComplex 2 A).space \ (segment ℝ a c ∪ segment ℝ c b) =
        segment ℝ a b \ {a, b} := by
      rw [hAcovers, ← hAends]
      ext x
      simp only [mem_sdiff, mem_union, mem_inter_iff]
      tauto
    rw [hdiffA]
    simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      (isPLHomeomorphOn_lineMap_Icc_segment hab).closure_sdiff_endpoints zero_lt_one
  have hfixinv (S : Set E) (hS : EqOn e id S) : EqOn e.symm id S := by
    intro x hx
    apply e.injective
    simpa only [id_eq, e.apply_symm_apply] using (hS hx).symm
  have hCinv : e.symm '' C = C := by
    calc
      e.symm '' C = e.symm '' (e '' C) := congrArg (e.symm '' ·) himageC.symm
      _ = C := by simp only [image_image, e.symm_apply_apply, image_id']
  have hmoveinv : e.symm '' (segment ℝ a c ∪ segment ℝ c b) = segment ℝ a b := by
    rw [← hmove]
    simp only [image_image, e.symm_apply_apply, image_id']
  refine ⟨e.symm, he.homeomorph_symm, hfixinv _ hfix, hfixinv _ hfront, hCinv, ?_⟩
  rw [boundaryComplex_space_of_closure_sdiff K A L hK.isCombinatorialManifoldWithBoundary
    hAball.isCombinatorialManifoldWithBoundary hAsub hL.isCombinatorialManifoldWithBoundary
    (hAspace.symm ▸ hLspace), hAdiff, hcomplement]
  change e.symm '' (boundaryComplex 2 K).space = R ∪ segment ℝ a b
  rw [hcover, image_union, (hfixinv _ hfixR).image_eq_self, hmoveinv]

end

section
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_triangle_edges_of_isPLBall_one_subcomplex
    {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLBall 1 K.space) (hKT : K.faces ⊆ (simplexBoundary T hT).faces) :
    ∃ s : Finset E, s ⊆ T ∧ (s.card = 1 ∨ s.card = 2) ∧
      K.space = ⋃ v ∈ s, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
  let s := T.filter (fun v => T.erase v ∈ K.faces)
  have hsT : s ⊆ T := Finset.filter_subset _ _
  have hspace : K.space = ⋃ v ∈ s, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := K.mem_space_iff.mp hx
      obtain ⟨w, hw, huw, hwcard⟩ := exists_face_superset_card_eq_of_isPLBall K hK hu
      have hwT := (hKT hw).1
      have hwproper : w ⊂ T := Finset.ssubset_iff_subset_ne.mpr
        ⟨hwT, fun heq => by rw [heq, hcard] at hwcard; omega⟩
      obtain ⟨v, hv, hwsub⟩ := Finset.ssubset_iff_exists_subset_erase.mp hwproper
      have hwEq : w = T.erase v := Finset.eq_of_subset_of_card_le hwsub (by
        rw [Finset.card_erase_of_mem hv, hcard, hwcard])
      refine mem_iUnion₂.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hwEq ▸ hw⟩, ?_⟩
      rw [← hwEq]
      exact convexHull_mono (Finset.coe_subset.mpr huw) hxu
    · intro x hx
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
      exact K.convexHull_subset_space (Finset.mem_filter.mp hv).2 hxv
  have hspos : 0 < s.card := by
    apply Finset.card_pos.mpr
    obtain ⟨x, hx⟩ := hK.nonempty
    rw [hspace] at hx
    obtain ⟨v, hv, _⟩ := mem_iUnion₂.mp hx
    exact ⟨v, hv⟩
  have hslt : s.card < T.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsT, ?_⟩
    intro heq
    have hsphere : IsPLSphere 1 K.space := by
      rw [hspace, heq]
      exact isPLSphere_biUnion_erase T hT hcard
    exact hK.not_isPLSphere hsphere
  exact ⟨s, hsT, by omega, hspace⟩

open Classical in
theorem exists_triangle_edges_of_isPLBall_boundary_inter
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {T : Finset E} (hT : T ∈ K.faces) (hcard : T.card = 3)
    (htrace : IsPLBall 1 ((boundaryComplex 2 K).space ∩ convexHull ℝ (T : Set E))) :
    ∃ s : Finset E, s ⊆ T ∧ (s.card = 1 ∨ s.card = 2) ∧
      (boundaryComplex 2 K).space ∩ convexHull ℝ (T : Set E) =
        ⋃ v ∈ s, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
  let B := boundaryComplex 2 K
  let _ : Finite B.faces :=
    ((Set.toFinite K.faces).subset (boundaryComplex_faces_subset 2 K)).to_subtype
  let L := restrict B (convexHull ℝ (T : Set E))
  let _ : Finite L.faces := (restrict_faces_finite B _).to_subtype
  have hspace : L.space = B.space ∩ convexHull ℝ (T : Set E) := by
    apply Subset.antisymm
    · exact subset_inter (space_mono_of_faces_subset (restrict_faces_subset B _))
        (restrict_space_subset B _)
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := B.mem_space_iff.mp hx.1
      have huK := boundaryComplex_faces_subset 2 K hu
      have hxuT : x ∈ convexHull ℝ ((u ∩ T : Finset E) : Set E) := by
        rw [Finset.coe_inter, ← K.convexHull_inter_convexHull huK hT]
        exact ⟨hxu, hx.2⟩
      have hne : (u ∩ T).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty,
          convexHull_empty] at hxuT
        exact hxuT
      exact L.convexHull_subset_space
        ⟨B.down_closed hu Finset.inter_subset_left hne,
          convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right)⟩ hxuT
  have hL : IsPLBall 1 L.space := hspace.symm ▸ htrace
  have hBK : IsPLSphere 1 B.space := isPLSphere_boundaryComplex_space_of_isPLBall K hK
  have hLT : L.faces ⊆ (simplexBoundary T (K.indep hT)).faces := by
    intro u hu
    have huK := boundaryComplex_faces_subset 2 K hu.1
    have hucent : u.centroid ℝ id ∈ Analysis.Convex.openSimplex u :=
      centroid_mem_openSimplex (K.nonempty_of_mem_faces huK)
    have huT : u ⊆ T := face_subset_of_mem_openSimplex_of_mem_convexHull K huK hT
      hucent (hu.2 (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull u hucent))
    have hucard := card_le_of_isPLSphere B hBK hu.1
    exact ⟨huT, K.nonempty_of_mem_faces huK, fun heq => by
      rw [heq, hcard] at hucard
      omega⟩
  obtain ⟨s, hsT, hscard, hs⟩ :=
    exists_triangle_edges_of_isPLBall_one_subcomplex (K.indep hT) hcard L hL hLT
  exact ⟨s, hsT, hscard, hspace.symm.trans hs⟩

open Classical in
theorem exists_triangle_boundary_arc_normal_form
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {T : Finset E} (hT : T ∈ K.faces) (hcard : T.card = 3)
    (htrace : IsPLBall 1 ((boundaryComplex 2 K).space ∩ convexHull ℝ (T : Set E))) :
    ∃ a b c : E, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ T = {c, a, b} ∧
      ((boundaryComplex 2 K).space ∩ convexHull ℝ (T : Set E) = segment ℝ a b ∨
        (boundaryComplex 2 K).space ∩ convexHull ℝ (T : Set E) =
          segment ℝ a c ∪ segment ℝ c b) := by
  obtain ⟨s, hsT, hscard, hs⟩ :=
    exists_triangle_edges_of_isPLBall_boundary_inter K hK hT hcard htrace
  rcases hscard with hc | hc
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hc
    have hcT := hsT (Finset.mem_singleton_self c)
    have hecard : (T.erase c).card = 2 := by
      rw [Finset.card_erase_of_mem hcT, hcard]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hecard
    have ha : a ∈ T.erase c := he.symm ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ T.erase c := he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hTc : T = {c, a, b} := by rw [← he, Finset.insert_erase hcT]
    refine ⟨a, b, c, hab, (Finset.mem_erase.mp ha).1.symm,
      (Finset.mem_erase.mp hb).1.symm, hTc, Or.inl ?_⟩
    simpa only [Finset.mem_singleton, iUnion_iUnion_eq_left, he, Finset.coe_pair,
      convexHull_pair] using hs
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    obtain ⟨c, hcT, hcs⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_pair hab, hcard]; decide : ({a, b} : Finset E).card < T.card)
    have ⟨hca, hcb⟩ : c ≠ a ∧ c ≠ b := by simpa using hcs
    have hTc : T = {c, a, b} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hcT, hsT⟩)
      rw [Finset.card_insert_of_notMem hcs, Finset.card_pair hab, hcard]
    refine ⟨a, b, c, hab, hca, hcb, hTc, Or.inr ?_⟩
    rw [hs, hTc]
    have he₀ : ({c, a, b} : Finset E).erase a = {c, b} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      aesop
    have he₁ : ({c, a, b} : Finset E).erase b = {c, a} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      aesop
    simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, he₀, he₁, Finset.coe_pair, convexHull_pair]
    rw [segment_symm ℝ c a, union_comm]

end

section
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLHomeomorphOn_disk_boundary_triangle_deletion
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall 2 K.space) (hL : IsPLBall 2 L.space)
    {T : Finset E} (hT : T ∈ K.faces) (hcard : T.card = 3)
    (htrace : IsPLBall 1 ((boundaryComplex 2 K).space ∩ convexHull ℝ (T : Set E)))
    (hLspace : L.space = closure (K.space \ convexHull ℝ (T : Set E)))
    {C : Set E} (hC : IsPolyhedron C)
    (htri : convexHull ℝ (T : Set E) \
      closure ((boundaryComplex 2 K).space \ convexHull ℝ (T : Set E)) ⊆ interior C) :
    ∃ e : E ≃ₜ E, IsPLHomeomorphOn e univ univ ∧ EqOn e id Cᶜ ∧
      EqOn e id (frontier C) ∧ e '' C = C ∧
      e '' (boundaryComplex 2 K).space = (boundaryComplex 2 L).space := by
  obtain ⟨a, b, c, hab, hca, hcb, rfl, hshape⟩ :=
    exists_triangle_boundary_arc_normal_form K hK hT hcard htrace
  simp only [Finset.coe_insert, Finset.coe_singleton] at hshape hLspace htri
  have hind := K.indep hT
  have hS := isPLSphere_boundaryComplex_space_of_isPLBall K hK
  have hcondition {F : Set E} {γ : ℝ → E}
      (hγ : IsPLHomeomorphOn γ (Icc 0 1) F) (hγ0 : γ 0 = a) (hγ1 : γ 1 = b)
      (hF : (boundaryComplex 2 K).space ∩ convexHull ℝ ({c, a, b} : Set E) = F) :
      convexHull ℝ ({c, a, b} : Set E) \ {a, b} ⊆ interior C := by
    have hFS : F ⊆ (boundaryComplex 2 K).space := hF.symm.subset.trans inter_subset_left
    have hdiff : (boundaryComplex 2 K).space \ convexHull ℝ ({c, a, b} : Set E) =
        (boundaryComplex 2 K).space \ F := by
      ext x
      have h := Set.ext_iff.mp hF x
      simp only [mem_sdiff, mem_inter_iff] at h ⊢
      tauto
    have hends : F ∩ closure ((boundaryComplex 2 K).space \ F) = {a, b} := by
      simpa only [hγ0, hγ1] using IsPLSphere.inter_closure_sdiff_eq_pair_of_Icc hS hγ hFS
    intro x hx
    apply htri ⟨hx.1, ?_⟩
    intro hxR
    have hxS : x ∈ (boundaryComplex 2 K).space :=
      closure_minimal sdiff_subset hS.isPolyhedron.isClosed hxR
    have hxF := hF.subset ⟨hxS, hx.1⟩
    rw [hdiff] at hxR
    exact hx.2 (hends.subset ⟨hxF, hxR⟩)
  rcases hshape with hshape | hshape
  · have hinterior := hcondition (isPLHomeomorphOn_lineMap_Icc_segment hab)
      (AffineMap.lineMap_apply_zero a b) (AffineMap.lineMap_apply_one a b) hshape
    exact exists_isPLHomeomorphOn_disk_boundary_one_edge_deletion K L hK hL
      hab hca hcb hT hshape hLspace hC hinterior
  · have hTpoly : IsPolyhedron (convexHull ℝ ({c, a, b} : Set E)) := by
      simpa only [Finset.coe_insert, Finset.coe_pair, Finset.coe_singleton] using
        isPolyhedron_convexHull_of_affineIndependent ({c, a, b} : Finset E) hind
    obtain ⟨N, hN, hTN, _⟩ :=
      exists_isPolyhedron_neighborhood hTpoly.isCompact isOpen_univ (subset_univ _)
    obtain ⟨u, hu, _, _, _, hua, hub, humove⟩ :=
      exists_isPLHomeomorphOn_segment_triangle_move hab hca hcb hind hN
        (sdiff_subset.trans hTN)
    have huArc : IsPLHomeomorphOn u (segment ℝ a b)
        (segment ℝ a c ∪ segment ℝ c b) := by
      rw [← humove]
      exact hu.restrict (isPLBall_segment hab).isPolyhedron (subset_univ _)
    have hγ := (isPLHomeomorphOn_lineMap_Icc_segment hab).trans huArc
    have hγ0 : (u ∘ AffineMap.lineMap (k := ℝ) a b) 0 = a := by
      rw [Function.comp_apply, AffineMap.lineMap_apply_zero, hua]
    have hγ1 : (u ∘ AffineMap.lineMap (k := ℝ) a b) 1 = b := by
      rw [Function.comp_apply, AffineMap.lineMap_apply_one, hub]
    exact exists_isPLHomeomorphOn_disk_boundary_two_edge_deletion K L hK hL
      hab hca hcb hT hshape hLspace hC (hcondition hγ hγ0 hγ1 hshape)

end

section
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLHomeomorphOn_disk_boundary_of_triangular_deletion_sequence
    {D β C : Set E} {subcells : Finset (Set E)}
    {P Q : Geometry.SimplicialComplex ℝ E × Finset (Set E)}
    (hsequence : Relation.ReflTransGen (IsFreeDiskCellDeletion D) P Q)
    (hP : IsPLDiskDecomposition P.1 P.2)
    (htriangles : ∀ F ∈ P.2, ∃ t ∈ P.1.faces, t.card = 3 ∧
      F = convexHull ℝ (t : Set E))
    (hsub : subcells ⊆ P.2) (hDcover : D = ⋃ F ∈ subcells, F)
    (hβP : β ⊆ (boundaryComplex 2 P.1).space) (hβD : β ⊆ D)
    (hC : IsPolyhedron C) (hinside : P.1.space \ β ⊆ interior C) :
    ∃ e : E ≃ₜ E, IsPLHomeomorphOn e univ univ ∧ EqOn e id Cᶜ ∧
      EqOn e id (frontier C) ∧ e '' C = C ∧
      e '' (boundaryComplex 2 P.1).space = (boundaryComplex 2 Q.1).space := by
  induction hsequence using Relation.ReflTransGen.head_induction_on with
  | refl =>
      refine ⟨Homeomorph.refl E, ?_, fun _ _ => rfl, fun _ _ => rfl,
        image_id _, image_id _⟩
      exact ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ,
        (isPiecewiseAffineOn_id isOpen_univ).congr fun _ hx =>
          (bijOn_id univ).invOn_invFunOn.1 hx⟩
  | @head P R hstep hsequence ih =>
      let _ : Finite P.1.faces := hP.finite_faces.to_subtype
      obtain ⟨hR, hRtriangles, t, ht, htcard, _, httrace, hRspace⟩ :=
        hstep.triangle_data htriangles
      let _ : Finite R.1.faces := hR.finite_faces.to_subtype
      have hsubR : subcells ⊆ R.2 := by
        obtain ⟨_, F, hF, hnot, _, _, hcells⟩ := hstep
        rw [hcells]
        intro G hG
        refine Finset.mem_erase.mpr ⟨?_, hsub hG⟩
        intro hGF
        apply hnot
        rw [hDcover, ← hGF]
        exact subset_iUnion_of_subset G (subset_iUnion_of_subset hG Subset.rfl)
      have hDR : D ⊆ R.1.space := by
        rw [hDcover]
        exact iUnion₂_subset fun F hF => hR.cell_subset (hsubR hF)
      have hRP : R.1.space ⊆ P.1.space := by
        rw [hRspace]
        exact closure_minimal sdiff_subset hP.isPLBall.isPolyhedron.isClosed
      have hβR : β ⊆ (boundaryComplex 2 R.1).space := fun x hx =>
        inter_boundaryComplex_space_subset_of_subset P.1 R.1
          hP.isPLBall.isCombinatorialManifoldWithBoundary
          hR.isPLBall.isCombinatorialManifoldWithBoundary hRP ⟨hDR (hβD hx), hβP hx⟩
      let A := simplexComplex t (P.1.indep ht)
      let _ : Finite A.faces := (simplexComplex_faces_finite t (P.1.indep ht)).to_subtype
      have hAspace : A.space = convexHull ℝ (t : Set E) :=
        simplexComplex_space t (P.1.indep ht) (P.1.nonempty_of_mem_faces ht)
      have hA : IsPLBall 2 A.space := hAspace.symm ▸
        isPLBall_convexHull_of_affineIndependent t (P.1.indep ht) htcard
      have hAP : A.space ⊆ P.1.space := hAspace.subset.trans (P.1.convexHull_subset_space ht)
      have hbd := boundary_inter_disk_complement_eq P.1 A R.1 hP.isPLBall hA hR.isPLBall hAP
        (hAspace.symm ▸ httrace) (hAspace.symm ▸ hRspace)
      have hβres : β ⊆ closure ((boundaryComplex 2 P.1).space \ convexHull ℝ (t : Set E)) := by
        rw [← hAspace, ← hbd]
        exact fun x hx => ⟨hβP hx, hDR (hβD hx)⟩
      have hmove : convexHull ℝ (t : Set E) \
          closure ((boundaryComplex 2 P.1).space \ convexHull ℝ (t : Set E)) ⊆ interior C := by
        intro x hx
        exact hinside ⟨P.1.convexHull_subset_space ht hx.1, fun hxβ => hx.2 (hβres hxβ)⟩
      obtain ⟨f, hf, hffix, hffront, hfC, hfbd⟩ :=
        exists_isPLHomeomorphOn_disk_boundary_triangle_deletion P.1 R.1 hP.isPLBall hR.isPLBall
          ht htcard (by simpa only [inter_comm] using httrace) hRspace hC hmove
      obtain ⟨g, hg, hgfix, hgfront, hgC, hgbd⟩ :=
        ih hR hRtriangles hsubR hβR (fun x hx => hinside ⟨hRP hx.1, hx.2⟩)
      refine ⟨f.trans g, hf.trans hg, ?_, ?_, ?_, ?_⟩
      · intro x hx
        change g (f x) = x
        rw [hffix hx]
        exact hgfix hx
      · intro x hx
        change g (f x) = x
        rw [hffront hx]
        exact hgfront hx
      · change (g ∘ f) '' C = C
        rw [image_comp, hfC, hgC]
      · change (g ∘ f) '' (boundaryComplex 2 P.1).space = _
        rw [image_comp, hfbd, hgbd]

open Classical in
theorem exists_isPLHomeomorphOn_disk_boundary_to_subdisk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {D β C : Set E} (hD : IsPLBall 2 D) (hDK : D ⊆ K.space)
    (hβK : β ⊆ (boundaryComplex 2 K).space) (hβD : β ⊆ D)
    (hC : IsPolyhedron C) (hinside : K.space \ β ⊆ interior C) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧ IsPLBall 2 L.space ∧
      L.space = D ∧ ∃ e : E ≃ₜ E, IsPLHomeomorphOn e univ univ ∧ EqOn e id Cᶜ ∧
        EqOn e id (frontier C) ∧ e '' C = C ∧
        e '' (boundaryComplex 2 K).space = (boundaryComplex 2 L).space := by
  obtain ⟨R, L, cells, subcells, cs, hRfin, hRK, htriangles, hR,
    hsub, hDcover, hL, hLD, _, _, hsequence⟩ :=
    hK.exists_triangular_deletion_sequence_to_subdisk hD hDK
  let _ : Finite R.faces := hRfin.to_subtype
  have hKR : IsPLHomeomorphOn (id : E → E) K.space R.space := by
    rw [hRK]
    exact hK.isPolyhedron.isPLHomeomorphOn_id
  have hbd : (boundaryComplex 2 R).space = (boundaryComplex 2 K).space := by
    simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn K R
      hK.isCombinatorialManifoldWithBoundary hKR
  obtain ⟨e, he, hfix, hfront, hset, himage⟩ :=
    exists_isPLHomeomorphOn_disk_boundary_of_triangular_deletion_sequence hsequence hR
      htriangles hsub hDcover (hbd.symm ▸ hβK) hβD hC (hRK.symm ▸ hinside)
  exact ⟨L, hL.finite_faces, hL.isPLBall, hLD, e, he, hfix, hfront, hset, hbd ▸ himage⟩

end

section
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C A B : Set E} {a b : E}

theorem IsBridgeDisk.subset (h : IsBridgeDisk C A B a b) : A ⊆ C := by
  obtain ⟨q, hq, hBC, hA, -, -, -⟩ := h
  rw [← hA]
  exact (image_mono (fun _ hx => by exact hx.1)).trans (hq.image_eq.subset.trans hBC)

theorem IsBridgeDisk.inter_frontier (h : IsBridgeDisk C A B a b) :
    A ∩ frontier C = {a, b} := by
  obtain ⟨q, hq, -, hA, hfr, hq0, hq1⟩ := h
  have hAB : A ⊆ B := by
    rw [← hA]
    exact (image_mono (fun _ hx => by exact hx.1)).trans hq.image_eq.subset
  calc
    A ∩ frontier C = A ∩ (B ∩ frontier C) := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hAB hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
    _ = q '' standardTriangleBase ∩ q '' standardTriangleSides := by rw [hfr, hA]
    _ = q '' (standardTriangleBase ∩ standardTriangleSides) :=
      (hq.bijOn.injOn.image_inter (fun _ hx => by exact hx.1) (fun _ hx => by exact hx.1)).symm
    _ = {a, b} := by rw [standardTriangleBase_inter_sides, image_pair, hq0, hq1]

theorem IsBridgeDisk.sdiff_subset_interior (h : IsBridgeDisk C A B a b) :
    A \ {a, b} ⊆ interior C := by
  rintro x ⟨hxA, hxends⟩
  by_contra hxint
  exact hxends (h.inter_frontier.subset ⟨hxA, subset_closure (h.subset hxA), hxint⟩)

theorem IsBridgeDisk.inter_boundary_subset (h : IsBridgeDisk C A B a b)
    {D : Set E} (hD : D ⊆ frontier C) : A ∩ D ⊆ {a, b} :=
  (inter_subset_inter_right A hD).trans h.inter_frontier.subset

theorem IsBridgeDisk.exists_parametrization [FiniteDimensional ℝ E]
    (h : IsBridgeDisk C A B a b) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) A ∧ γ 0 = a ∧ γ 1 = b := by
  obtain ⟨q, hq, -, hA, -, hq0, hq1⟩ := h
  let α := AffineMap.lineMap (k := ℝ) (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0]
  have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1, 0] := by
    intro heq
    have h0 := congrFun heq 0
    norm_num at h0
  have hα : IsPLHomeomorphOn α (Icc 0 1) standardTriangleBase := by
    rw [standardTriangleBase_eq_segment]
    exact isPLHomeomorphOn_lineMap_Icc_segment hne
  have hbase : IsPolyhedron standardTriangleBase := by
    rw [standardTriangleBase_eq_segment]
    exact (isPLBall_segment hne).isPolyhedron
  have hqbase := hq.restrict hbase (fun _ hx => hx.1)
  rw [hA] at hqbase
  refine ⟨q ∘ α, hα.trans hqbase, ?_, ?_⟩
  · simpa only [Function.comp_apply, α, AffineMap.lineMap_apply_zero] using hq0
  · simpa only [Function.comp_apply, α, AffineMap.lineMap_apply_one] using hq1

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C A B D U : Set E} {a b : E}

open Classical in
theorem IsBridgeDisk.boundary_eq (h : IsBridgeDisk C A B a b)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hKB : K.space = B) :
    (boundaryComplex 2 K).space = A ∪ (B ∩ frontier C) := by
  obtain ⟨q, hq, _, hbase, hsides, _, _⟩ := h
  rw [← hq.image_stdSimplexBoundary_eq_boundaryComplex K hKB,
    ← standardTriangleBase_union_sides, image_union, hbase, ← hsides]

theorem IsBridgeDisk.isPLBall_inter_frontier (h : IsBridgeDisk C A B a b) :
    IsPLBall 1 (B ∩ frontier C) := by
  classical
  have hcopy := h
  obtain ⟨q, hq, _, _, _, _, _⟩ := hcopy
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  obtain ⟨K, hKfin, hKB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := h.exists_parametrization
  have hbd := h.boundary_eq K hKB
  have hAβ : A ∩ (B ∩ frontier C) = {a, b} := by
    have hAB : A ⊆ B := (subset_union_left.trans hbd.symm.subset).trans
      ((boundaryComplex_space_subset 2 K).trans hKB.subset)
    calc
      A ∩ (B ∩ frontier C) = A ∩ frontier C := by
        ext x
        exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hAB hx.1, hx.2⟩⟩
      _ = {a, b} := h.inter_frontier
  obtain ⟨R, δ, hδ, _, _, hAR, hmeet⟩ := exists_complementary_arc_of_isPLSphere_one
    (isPLSphere_boundaryComplex_space_of_isPLBall K (hKB.symm ▸ hB)) hγ
    (hbd.symm ▸ subset_union_left)
  have hR : R = B ∩ frontier C := by
    rw [hγ0, hγ1] at hmeet
    ext x
    have hc := Set.ext_iff.mp (hAR.trans hbd) x
    have hm := Set.ext_iff.mp (hmeet.trans hAβ.symm) x
    simp only [mem_union, mem_inter_iff] at hc hm
    tauto
  rw [← hR]
  exact (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hδ

open Classical in
theorem IsBridgeDisk.closure_boundary_sdiff_inter_frontier
    (h : IsBridgeDisk C A B a b)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hKB : K.space = B) :
    closure ((boundaryComplex 2 K).space \ (B ∩ frontier C)) = A := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := h.exists_parametrization
  have hbd := h.boundary_eq K hKB
  have hAB : A ⊆ B :=
    (subset_union_left.trans hbd.symm.subset).trans
      ((boundaryComplex_space_subset 2 K).trans hKB.subset)
  have hdiff : (boundaryComplex 2 K).space \ (B ∩ frontier C) = A \ {a, b} := by
    rw [hbd]
    ext x
    have hmeet := Set.ext_iff.mp h.inter_frontier x
    simp only [mem_sdiff, mem_union, mem_inter_iff] at hmeet ⊢
    constructor
    · rintro ⟨hxA | hxβ, hnot⟩
      · exact ⟨hxA, fun hx => hnot ⟨hAB hxA, (hmeet.mpr hx).2⟩⟩
      · exact (hnot hxβ).elim
    · rintro ⟨hxA, hnot⟩
      exact ⟨Or.inl hxA, fun hxβ => hnot (hmeet.mp ⟨hxA, hxβ.2⟩)⟩
  rw [hdiff, ← hγ0, ← hγ1]
  exact hγ.closure_sdiff_endpoints zero_lt_one

theorem IsBridgeDisk.arc_eq (h : IsBridgeDisk C A B a b)
    {A' : Set E} {a' b' : E} (h' : IsBridgeDisk C A' B a' b') : A = A' := by
  have hcopy := h'
  obtain ⟨q, hq, _, _, _, _, _⟩ := hcopy
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  obtain ⟨K, hKfin, hKB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  exact (h.closure_boundary_sdiff_inter_frontier K hKB).symm.trans
    (h'.closure_boundary_sdiff_inter_frontier K hKB)

open Classical in
theorem IsBridgeDisk.exists_isPLHomeomorphOn_to_subdisk
    (h : IsBridgeDisk C A B a b) (hC : IsPolyhedron C)
    (hD : IsPLBall 2 D) (hDB : D ⊆ B) (hβD : B ∩ frontier C ⊆ D) :
    ∃ e : E ≃ₜ E, IsPLHomeomorphOn e univ univ ∧ EqOn e id Cᶜ ∧
      EqOn e id (frontier C) ∧ e '' C = C ∧ IsBridgeDisk C (e '' A) D a b := by
  have hcopy := h
  obtain ⟨q, hq, hBC, _, _, _, _⟩ := hcopy
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  obtain ⟨K, hKfin, hKB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hbd := h.boundary_eq K hKB
  have hβK : B ∩ frontier C ⊆ (boundaryComplex 2 K).space :=
    subset_union_right.trans hbd.symm.subset
  have hinside : K.space \ (B ∩ frontier C) ⊆ interior C := by
    rintro x ⟨hxK, hxβ⟩
    have hxB := hKB.subset hxK
    exact (mem_interior_iff_notMem_frontier (hBC hxB)).mpr fun hx => hxβ ⟨hxB, hx⟩
  obtain ⟨L, hLfin, hL, hLD, e, he, hfix, hfront, heC, hebd⟩ :=
    exists_isPLHomeomorphOn_disk_boundary_to_subdisk K (hKB.symm ▸ hB) hD
      (hDB.trans hKB.symm.subset) hβK hβD hC hinside
  let _ : Finite L.faces := hLfin.to_subtype
  have heβ : e '' (B ∩ frontier C) = B ∩ frontier C := by
    exact (show EqOn e id (B ∩ frontier C) from fun _ hx => hfront hx.2).image_eq.trans
      (image_id _)
  have hefront : e '' frontier C = frontier C := hfront.image_eq.trans (image_id _)
  have hLβ : L.space ∩ frontier C = B ∩ frontier C := by
    rw [hLD]
    exact Subset.antisymm (fun _ hx => ⟨hDB hx.1, hx.2⟩) fun _ hx => ⟨hβD hx, hx.2⟩
  have hbdL : (boundaryComplex 2 L).space = e '' A ∪ (B ∩ frontier C) := by
    rw [← hebd, hbd, image_union, heβ]
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := h.exists_parametrization
  have hγe := hγ.trans (he.restrict
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ).isPolyhedron (subset_univ _))
  have ha : a ∈ frontier C := (h.inter_frontier.symm.subset (Or.inl rfl)).2
  have hb : b ∈ frontier C := (h.inter_frontier.symm.subset (Or.inr rfl)).2
  have hγe0 : (e ∘ γ) 0 = a := by simp only [Function.comp_apply, hγ0, hfront ha, id_eq]
  have hγe1 : (e ∘ γ) 1 = b := by simp only [Function.comp_apply, hγ1, hfront hb, id_eq]
  have hends : e '' A ∩ frontier C = {(e ∘ γ) 0, (e ∘ γ) 1} := by
    rw [← hefront, ← image_inter e.injective, h.inter_frontier, image_pair,
      hfront ha, hfront hb, hγe0, hγe1]
    rfl
  have hnew := exists_isBridgeDisk_of_boundary_cover L hL (hLD.subset.trans (hDB.trans hBC))
    hγe (subset_union_left.trans hbdL.symm.subset)
    (hLβ.subset.trans (subset_union_right.trans hbdL.symm.subset))
    (hbdL.subset.trans (union_subset_union_right _ inter_subset_right)) hends
  rw [hLD, hγe0, hγe1] at hnew
  exact ⟨e, he, hfix, hfront, heC, hnew⟩

theorem IsBridgeDisk.exists_isPLHomeomorphOn_map_arc_to_subdisk
    (h : IsBridgeDisk C A B a b) (hC : IsPolyhedron C) {A' : Set E}
    (h' : IsBridgeDisk C A' D a b) (hDB : D ⊆ B) (hβD : B ∩ frontier C ⊆ D) :
    ∃ e : E ≃ₜ E, IsPLHomeomorphOn e univ univ ∧ EqOn e id Cᶜ ∧
      EqOn e id (frontier C) ∧ e '' C = C ∧ e '' A = A' := by
  have hcopy := h'
  obtain ⟨q, hq, _, _, _, _, _⟩ := hcopy
  obtain ⟨e, he, hfix, hfront, heC, hnew⟩ :=
    h.exists_isPLHomeomorphOn_to_subdisk hC ⟨q, hq⟩ hDB hβD
  exact ⟨e, he, hfix, hfront, heC, hnew.arc_eq h'⟩

theorem IsBridgeDisk.exists_isPLHomeomorphOn_arc_subset_open
    (h : IsBridgeDisk C A B a b) (hC : IsPolyhedron C)
    (hU : IsOpen U) (hβU : B ∩ frontier C ⊆ U) :
    ∃ (D : Set E) (e : E ≃ₜ E), IsPLBall 2 D ∧ D ⊆ B ∩ U ∧
      B ∩ frontier C ⊆ D ∧ D ∈ 𝓝ˢ[B] (B ∩ frontier C) ∧
      IsPLHomeomorphOn e univ univ ∧ EqOn e id Cᶜ ∧ EqOn e id (frontier C) ∧
      e '' C = C ∧ e '' A ⊆ U ∧ IsBridgeDisk C (e '' A) D a b := by
  have hcopy := h
  obtain ⟨q, hq, _, _, hβ, _, _⟩ := hcopy
  have hβbd : B ∩ frontier C ⊆ q '' stdSimplexBoundary 2 := by
    rw [hβ]
    exact image_mono (subset_union_right.trans standardTriangleBase_union_sides.subset)
  obtain ⟨D, hD, hDBU, hβD, hDnhds⟩ := hq.exists_isPLBall_neighborhood_boundary_arc
    h.isPLBall_inter_frontier hβbd hU hβU
  obtain ⟨e, he, hfix, hfront, heC, hbridge⟩ :=
    h.exists_isPLHomeomorphOn_to_subdisk hC hD (hDBU.trans inter_subset_left) hβD
  have heAD : e '' A ⊆ D := by
    obtain ⟨qD, hqD, _, hbase, _, _, _⟩ := hbridge
    rw [← hbase]
    exact (image_mono (fun _ hx => by exact hx.1)).trans hqD.image_eq.subset
  exact ⟨D, e, hD, hDBU, hβD, hDnhds, he, hfix, hfront, heC,
    heAD.trans (hDBU.trans inter_subset_right), hbridge⟩

end DifferentialGeometry.Topology.PiecewiseLinear
