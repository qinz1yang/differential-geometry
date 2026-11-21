/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryBallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphBoundaryDisks
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphResidualCover
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorDensity

@[expose] public section

section BoundaryBallComplement

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable local instance boundaryBallComplementDecidableEq :
    DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_of_isPLSphere_boundaryComplex
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : IsPLSphere 2 (boundaryComplex 3 K).space) : IsPLBall 3 K.space := by
  have hfront : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space hK
  have hopen : IsOpen (K.space \ (boundaryComplex 3 K).space) := by
    rw [← hfront, self_sdiff_frontier]
    exact isOpen_interior
  have hne : (K.space \ (boundaryComplex 3 K).space).Nonempty :=
    closure_nonempty_iff.mp ((hB.nonempty.mono (boundaryComplex_space_subset 3 K)).mono
      hK.space_subset_closure_sdiff_boundaryComplex_space)
  exact (hB.isPLBall_of_isOpen_sdiff (isPolyhedron_space K).isCompact
    (boundaryComplex_space_subset 3 K) hopen hne).1

open Classical in
theorem isPLBall_closure_sdiff_of_boundary_disk_euclidean
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsPLBall 3 K.space) {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsPLBall 3 A) (hAK : A ⊆ K.space)
    (hD : IsPLBall 2 (A ∩ (boundaryComplex 3 K).space)) :
    IsPLBall 3 (closure (K.space \ A)) := by
  obtain ⟨C, hCfin, hCspace⟩ := hA.isPolyhedron.exists_simplicialComplex
  let _ : Finite C.faces := hCfin.to_subtype
  obtain ⟨R, H, hRfin, hR, hRspace, hH, -⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_boundary_complement K C
      (hCspace.symm ▸ hA) (hCspace.symm ▸ hAK) (by rw [hCspace]; exact hD)
  let _ : Finite R.faces := hRfin.to_subtype
  have hsphere := (isPLSphere_boundaryComplex_space_of_isPLBall K hK).of_isPLHomeomorphOn hH
  have hball := hR.isPLBall_of_isPLSphere_boundaryComplex R hsphere
  simpa only [hRspace, hCspace] using hball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLBall_closure_sdiff_of_boundary_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 3 K.space)
    {A : Set E} (hA : IsPLBall 3 A) (hAK : A ⊆ K.space)
    (hD : IsPLBall 2 (A ∩ (boundaryComplex 3 K).space)) :
    IsPLBall 3 (closure (K.space \ A)) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 2) (by simp) (0 : EuclideanSpace ℝ (Fin 3)) Filter.univ_mem
  let R := simplexComplex T hT
  let _ : Finite R.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hRspace : R.space = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hR : IsPLBall 3 R.space := hRspace.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hcard
  obtain ⟨f, hf⟩ := hK
  obtain ⟨g, hg⟩ := hR
  have hK : IsPLBall 3 K.space := ⟨f, hf⟩
  have hR : IsPLBall 3 R.space := ⟨g, hg⟩
  let u := g ∘ Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 4))
  have hu : IsPLHomeomorphOn u K.space R.space := hf.symm.trans hg
  have hA' := hA.of_isPLHomeomorphOn (hu.restrict hA.isPolyhedron hAK)
  have hD' : IsPLBall 2 ((u '' A) ∩ (boundaryComplex 3 R).space) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn K R
      hK.isCombinatorialManifoldWithBoundary hu,
      ← hu.bijOn.injOn.image_inter hAK (boundaryComplex_space_subset 3 K)]
    exact hD.of_isPLHomeomorphOn
      (hu.restrict hD.isPolyhedron (inter_subset_left.trans hAK))
  have hball := isPLBall_closure_sdiff_of_boundary_disk_euclidean R hR hA'
    ((image_mono hAK).trans hu.image_eq.subset) hD'
  have himage : u '' closure (K.space \ A) = closure (R.space \ u '' A) := by
    rw [hu.image_closure hK.isPolyhedron.isCompact sdiff_subset,
      hu.bijOn.injOn.image_sdiff_subset hAK, hu.image_eq]
  rw [← himage] at hball
  exact hball.of_isPLHomeomorphOn (hu.restrict
    (hK.isPolyhedron.closure_sdiff hA.isPolyhedron)
    (closure_minimal sdiff_subset hK.isPolyhedron.isClosed)).symm

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryBallComplement

section BoundaryBallFamilyComplement

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem boundary_contact_after_ball_deletion
    (K C R Z : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite C.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hC : IsPLBall 3 C.space)
    (hZ : IsPLBall 3 Z.space) (hCK : C.space ⊆ K.space) (hZK : Z.space ⊆ K.space)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hRspace : R.space = closure (K.space \ C.space))
    (hZB : IsPLBall 2 (Z.space ∩ (boundaryComplex 3 K).space))
    (hI : Disjoint Z.space C.space ∨
      IsPLBall 2 (Z.space ∩ C.space) ∧
        IsPLBall 1 (Z.space ∩ C.space ∩ (boundaryComplex 3 K).space)) :
    Z.space ⊆ R.space ∧ Z.space ∩ (boundaryComplex 3 R).space =
      (Z.space ∩ (boundaryComplex 3 K).space) ∪ (Z.space ∩ C.space) := by
  have hbd := boundaryComplex_space_of_closure_sdiff K C R hK
    hC.isCombinatorialManifoldWithBoundary hCK hR hRspace
  have hclosedK : IsClosed (boundaryComplex 3 K).space :=
    let _ : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
    (isPolyhedron_space (boundaryComplex 3 K)).isClosed
  have hclosedC : IsClosed (boundaryComplex 3 C).space :=
    let _ : Finite (boundaryComplex 3 C).faces := (boundaryComplex_faces_finite 3 C).to_subtype
    (isPolyhedron_space (boundaryComplex 3 C)).isClosed
  have hsubK : closure ((boundaryComplex 3 K).space \ C.space) ⊆
      (boundaryComplex 3 K).space := closure_minimal sdiff_subset hclosedK
  have hsubC : closure ((boundaryComplex 3 C).space \ (boundaryComplex 3 K).space) ⊆ C.space :=
    (closure_minimal sdiff_subset hclosedC).trans (boundaryComplex_space_subset 3 C)
  have hleft : Z.space ∩ (boundaryComplex 3 R).space ⊆
      (Z.space ∩ (boundaryComplex 3 K).space) ∪ (Z.space ∩ C.space) := by
    rw [hbd]
    rintro x ⟨hxZ, hx | hx⟩
    · exact Or.inl ⟨hxZ, hsubK hx⟩
    · exact Or.inr ⟨hxZ, hsubC hx⟩
  rcases hI with hdis | ⟨hI, hIB⟩
  · refine ⟨?_, Subset.antisymm hleft ?_⟩
    · rw [hRspace]
      exact fun x hx => subset_closure ⟨hZK hx, fun hxC => disjoint_left.mp hdis hx hxC⟩
    · rw [hbd]
      rintro x (⟨hxZ, hxB⟩ | ⟨hxZ, hxC⟩)
      · exact ⟨hxZ, Or.inl (subset_closure
          ⟨hxB, fun hxC => disjoint_left.mp hdis hxZ hxC⟩)⟩
      · exact (disjoint_left.mp hdis hxZ hxC).elim
  · have hZdense : closure (Z.space \ C.space) = Z.space := by
      have heq : Z.space \ C.space = Z.space \ (Z.space ∩ C.space) := by
        ext x
        simp only [mem_sdiff, mem_inter_iff]
        tauto
      rw [heq]
      exact hZ.closure_sdiff_eq_of_isPLBall hI inter_subset_left (by omega)
    have hZd : Z.space ⊆ R.space := by
      rw [hRspace, ← hZdense]
      exact closure_mono (sdiff_subset_sdiff_left hZK)
    have hIdC : Z.space ∩ C.space ⊆ (boundaryComplex 3 C).space := by
      rw [inter_comm] at hI ⊢
      exact hK.inter_subset_boundaryComplex_of_isPLBall C hC hCK hZ hZK hI
    have hIdense : closure ((Z.space ∩ C.space) \ (boundaryComplex 3 K).space) =
        Z.space ∩ C.space := by
      have heq : (Z.space ∩ C.space) \ (boundaryComplex 3 K).space =
          (Z.space ∩ C.space) \
            ((Z.space ∩ C.space) ∩ (boundaryComplex 3 K).space) := by
        ext x
        simp only [mem_sdiff, mem_inter_iff]
        tauto
      rw [heq]
      exact (show IsPLBall 2 (Z.space ∩ C.space) from by
        simpa [Set.inter_comm] using hI).closure_sdiff_eq_of_isPLBall hIB inter_subset_left (by omega)
    have hZIB : IsPLBall 1 ((Z.space ∩ (boundaryComplex 3 K).space) ∩ C.space) := by
      convert hIB using 1
      ext x
      simp only [mem_inter_iff]
      tauto
    have hBdense : closure ((Z.space ∩ (boundaryComplex 3 K).space) \ C.space) =
        Z.space ∩ (boundaryComplex 3 K).space := by
      have heq : (Z.space ∩ (boundaryComplex 3 K).space) \ C.space =
          (Z.space ∩ (boundaryComplex 3 K).space) \
            ((Z.space ∩ (boundaryComplex 3 K).space) ∩ C.space) := by
        ext x
        simp only [mem_sdiff, mem_inter_iff]
        tauto
      rw [heq]
      exact hZB.closure_sdiff_eq_of_isPLBall hZIB inter_subset_left (by omega)
    refine ⟨hZd, Subset.antisymm hleft ?_⟩
    rw [hbd]
    rintro x (hxB | hxI)
    · refine ⟨hxB.1, Or.inl ?_⟩
      have hsub : Z.space ∩ (boundaryComplex 3 K).space ⊆
          closure ((boundaryComplex 3 K).space \ C.space) := by
        rw [← hBdense]
        exact closure_mono (sdiff_subset_sdiff_left inter_subset_right)
      exact hsub hxB
    · refine ⟨hxI.1, Or.inr ?_⟩
      have hsub : Z.space ∩ C.space ⊆
          closure ((boundaryComplex 3 C).space \ (boundaryComplex 3 K).space) := by
        rw [← hIdense]
        exact closure_mono (sdiff_subset_sdiff_left hIdC)
      exact hsub hxI

open Classical in
theorem isPLBall_boundary_contact_union_of_ball_family
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {ι : Type*}
    (C : ι → Geometry.SimplicialComplex ℝ E) [∀ i, Finite (C i).faces]
    (hC : ∀ i, IsPLBall 3 (C i).space) (hCK : ∀ i, (C i).space ⊆ K.space)
    (hB : ∀ i, IsPLBall 2 ((C i).space ∩ (boundaryComplex 3 K).space))
    (hI : ∀ i j, i ≠ j → Disjoint (C i).space (C j).space ∨
      IsPLBall 2 ((C i).space ∩ (C j).space) ∧
        IsPLBall 1 ((C i).space ∩ (C j).space ∩ (boundaryComplex 3 K).space))
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (C i).space ∩ (C j).space ∩ (C k).space = ∅)
    (d : Finset ι) {i : ι} (hi : i ∉ d) :
    IsPLBall 2 (((C i).space ∩ (boundaryComplex 3 K).space) ∪
      ⋃ j ∈ d, (C i).space ∩ (C j).space) := by
  classical
  let a := d.filter fun j => ¬Disjoint (C i).space (C j).space
  let S := boundaryComplex 3 (C i)
  let A := (C i).space ∩ (boundaryComplex 3 K).space
  let D := fun j => (C i).space ∩ (C j).space
  let _ : Finite S.faces := (boundaryComplex_faces_finite 3 (C i)).to_subtype
  have hne (j : ι) (hj : j ∈ d) : i ≠ j := fun hij => hi (hij ▸ hj)
  have hpair (j : ι) (hj : j ∈ a) :
      IsPLBall 2 (D j) ∧ IsPLBall 1 (D j ∩ (boundaryComplex 3 K).space) :=
    (hI i j (hne j (Finset.mem_filter.mp hj).1)).resolve_left (Finset.mem_filter.mp hj).2
  have hAB : A ⊆ S.space := inter_boundaryComplex_space_subset_of_subset K (C i) hK
    (hC i).isCombinatorialManifoldWithBoundary (hCK i)
  have hDB (j : ι) (hj : j ∈ a) : D j ⊆ S.space :=
    hK.inter_subset_boundaryComplex_of_isPLBall (C i) (hC i) (hCK i)
      (hC j) (hCK j) (hpair j hj).1
  have hDI (j : ι) (hj : j ∈ a) : IsPLBall 1 (A ∩ D j) := by
    convert (hpair j hj).2 using 1
    ext x
    simp only [A, D, mem_inter_iff]
    tauto
  have hdis (j : ι) (hj : j ∈ a) (k : ι) (hk : k ∈ a) (hjk : j ≠ k) :
      Disjoint (D j) (D k) := by
    apply disjoint_left.mpr
    rintro x ⟨hxC, hxj⟩ ⟨-, hxk⟩
    have hx : x ∈ (C i).space ∩ (C j).space ∩ (C k).space := ⟨⟨hxC, hxj⟩, hxk⟩
    rw [htriple i j k (hne j (Finset.mem_filter.mp hj).1)
      (hne k (Finset.mem_filter.mp hk).1) hjk] at hx
    exact hx
  have heq : (⋃ j ∈ a, D j) = ⋃ j ∈ d, D j := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun j hj => subset_iUnion₂_of_subset j
        (Finset.mem_filter.mp hj).1 subset_rfl
    · rintro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr
        ⟨hj, fun hdis => disjoint_left.mp hdis hxj.1 hxj.2⟩, hxj⟩
  have hS₀ : IsCombinatorialManifold 2 S :=
    isCombinatorialManifold_boundaryComplex (C i) (hC i).isCombinatorialManifoldWithBoundary
  have hS := hS₀.isCombinatorialManifoldWithBoundary
  have h := hS.isPLBall_union_iUnion_of_pairwiseDisjoint_in_surface (hB i) hAB a D
    (fun j hj => (hpair j hj).1) hDB hDI hdis
  rwa [heq] at h

open Classical in
theorem exists_isPLBall_complement_of_finite_boundary_ball_family
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 3 K.space)
    {ι : Type*} (C : ι → Geometry.SimplicialComplex ℝ E) [∀ i, Finite (C i).faces]
    (hC : ∀ i, IsPLBall 3 (C i).space) (hCK : ∀ i, (C i).space ⊆ K.space)
    (hB : ∀ i, IsPLBall 2 ((C i).space ∩ (boundaryComplex 3 K).space))
    (hI : ∀ i j, i ≠ j → Disjoint (C i).space (C j).space ∨
      IsPLBall 2 ((C i).space ∩ (C j).space) ∧
        IsPLBall 1 ((C i).space ∩ (C j).space ∩ (boundaryComplex 3 K).space))
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (C i).space ∩ (C j).space ∩ (C k).space = ∅) (d : Finset ι) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧ IsPLBall 3 R.space ∧
      R.space = closure (K.space \ ⋃ i ∈ d, (C i).space) ∧
      ∀ i ∉ d, (C i).space ⊆ R.space ∧
        (C i).space ∩ (boundaryComplex 3 R).space =
          ((C i).space ∩ (boundaryComplex 3 K).space) ∪
            ⋃ j ∈ d, (C i).space ∩ (C j).space := by
  classical
  induction d using Finset.induction_on with
  | empty =>
      refine ⟨K, Set.toFinite K.faces, hK, ?_, fun i _ => ⟨hCK i, ?_⟩⟩
      · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty]
        exact hK.isPolyhedron.isClosed.closure_eq.symm
      · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
  | @insert a d had ih =>
      obtain ⟨R, hRfin, hR, hRspace, hcontacts⟩ := ih
      let _ : Finite R.faces := hRfin.to_subtype
      have haR := (hcontacts a had).1
      have haB : IsPLBall 2 ((C a).space ∩ (boundaryComplex 3 R).space) := by
        rw [(hcontacts a had).2]
        exact isPLBall_boundary_contact_union_of_ball_family K
          hK.isCombinatorialManifoldWithBoundary C hC hCK hB hI htriple d had
      have hball := isPLBall_closure_sdiff_of_boundary_disk R hR (hC a) haR haB
      obtain ⟨S, hSfin, hSspace⟩ := hball.isPolyhedron.exists_simplicialComplex
      let _ : Finite S.faces := hSfin.to_subtype
      have hS : IsPLBall 3 S.space := hSspace.symm ▸ hball
      have hspace : S.space = closure (K.space \ ⋃ i ∈ insert a d, (C i).space) := by
        rw [hSspace, hRspace]
        have hclose : closure (closure (K.space \ ⋃ i ∈ d, (C i).space) \ (C a).space) =
            closure ((K.space \ ⋃ i ∈ d, (C i).space) \ (C a).space) := by
          apply Subset.antisymm
          · apply closure_minimal
            · intro x hx
              have hx' := (hC a).isPolyhedron.isClosed.isOpen_compl.inter_closure
                ⟨hx.2, hx.1⟩
              simpa only [sdiff_eq, inter_comm] using hx'
            · exact isClosed_closure
          · exact closure_mono (sdiff_subset_sdiff_left subset_closure)
        rw [hclose]
        congr 1
        ext x
        simp only [mem_sdiff, mem_iUnion, Finset.mem_insert]
        aesop
      refine ⟨S, hSfin, hS, hspace, fun i hi => ?_⟩
      have hid : i ∉ d := fun hid => hi (Finset.mem_insert_of_mem hid)
      have hia : i ≠ a := fun hia => hi (hia ▸ Finset.mem_insert_self a d)
      have hpair : Disjoint (C i).space (C a).space ∨
          IsPLBall 2 ((C i).space ∩ (C a).space) ∧
            IsPLBall 1 ((C i).space ∩ (C a).space ∩ (boundaryComplex 3 R).space) := by
        rcases hI i a hia with hdis | ⟨hIa, hIaB⟩
        · exact Or.inl hdis
        · refine Or.inr ⟨hIa, ?_⟩
          have heq : (C i).space ∩ (C a).space ∩ (boundaryComplex 3 R).space =
              (C i).space ∩ (C a).space ∩ (boundaryComplex 3 K).space := by
            ext x
            constructor
            · rintro ⟨⟨hxi, hxa⟩, hxR⟩
              rcases (hcontacts i hid).2.subset ⟨hxi, hxR⟩ with hx | hx
              · exact ⟨⟨hxi, hxa⟩, hx.2⟩
              · obtain ⟨j, hj, hxij⟩ := mem_iUnion₂.mp hx
                have hx : x ∈ (C i).space ∩ (C a).space ∩ (C j).space :=
                  ⟨⟨hxi, hxa⟩, hxij.2⟩
                rw [htriple i a j hia (fun hij => hid (hij ▸ hj))
                  (fun haj => had (haj ▸ hj))] at hx
                exact hx.elim
            · rintro ⟨⟨hxi, hxa⟩, hxK⟩
              exact ⟨⟨hxi, hxa⟩, ((hcontacts i hid).2.symm.subset (Or.inl ⟨hxi, hxK⟩)).2⟩
          rw [heq]
          exact hIaB
      have hiB : IsPLBall 2 ((C i).space ∩ (boundaryComplex 3 R).space) := by
        rw [(hcontacts i hid).2]
        exact isPLBall_boundary_contact_union_of_ball_family K
          hK.isCombinatorialManifoldWithBoundary C hC hCK hB hI htriple d hid
      obtain ⟨hiS, hiB⟩ := boundary_contact_after_ball_deletion R (C a) S (C i)
        hR.isCombinatorialManifoldWithBoundary (hC a) (hC i) haR (hcontacts i hid).1
        hS.isCombinatorialManifoldWithBoundary hSspace hiB hpair
      refine ⟨hiS, ?_⟩
      rw [hiB, (hcontacts i hid).2]
      simp only [Finset.set_biUnion_insert]
      ac_rfl

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryBallFamilyComplement

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLBall_closure_sdiff_derivedNeighborhood_boundary_graph
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 3 K.space)
    (hL : L.faces ⊆ (boundaryComplex 3 K).faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) :
    IsPLBall 3 (closure (K.space \ (derivedNeighborhood K L).space)) := by
  classical
  have hLK := hL.trans (boundaryComplex_faces_subset 3 K)
  let _ : Finite L.faces := ((Set.toFinite K.faces).subset hLK).to_subtype
  let _ : Finite L.vertices := (SimplicialComplex.finite_vertices L).to_subtype
  let _ : Fintype L.vertices := Fintype.ofFinite _
  let _ : Finite (boundaryComplex 3 K).faces :=
    (boundaryComplex_faces_finite 3 K).to_subtype
  let C := fun v : L.vertices => graphDualCell K L v.1
  let _ : ∀ v : L.vertices, Finite (C v).faces :=
    fun v => (graphDualCell_faces_finite K L v.1).to_subtype
  have hC (v : L.vertices) : IsPLBall 3 (C v).space :=
    hK.isCombinatorialManifoldWithBoundary.isPLBall_graphDualCell K L hLK hcard v.2
  have hCK (v : L.vertices) : (C v).space ⊆ K.space :=
    (graphDualCell_space_subset K L v.1).trans (derivedNeighborhood_space_subset K L)
  have hB (v : L.vertices) : IsPLBall 2 ((C v).space ∩ (boundaryComplex 3 K).space) :=
    hK.isCombinatorialManifoldWithBoundary.isPLBall_graphDualCell_inter_boundary K L hL hcard v.2
  have hI (v w : L.vertices) (hvw : v ≠ w) :
      Disjoint (C v).space (C w).space ∨
        IsPLBall 2 ((C v).space ∩ (C w).space) ∧
          IsPLBall 1 ((C v).space ∩ (C w).space ∩ (boundaryComplex 3 K).space) := by
    have hvw' : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
    by_cases he : {v.1, w.1} ∈ L.faces
    · right
      rw [graphDualCell_space_inter K L hLK hcard hvw' he]
      refine ⟨hK.isCombinatorialManifoldWithBoundary.isPLBall_splittingDisk K
        (hLK he) (Finset.card_pair hvw') (by omega), ?_⟩
      rw [splittingDisk_space_inter_subcomplex K (boundaryComplex 3 K)
        (boundaryComplex_faces_subset 3 K) (hL he)]
      have hBd := (isCombinatorialManifold_boundaryComplex K
        hK.isCombinatorialManifoldWithBoundary).isCombinatorialManifoldWithBoundary
      exact hBd.isPLBall_splittingDisk _ (hL he) (Finset.card_pair hvw') (by omega)
    · exact Or.inl (disjoint_iff_inter_eq_empty.mpr
        (graphDualCell_space_inter_eq_empty K L hLK hcard v.2 w.2 hvw' he))
  have htriple (v w z : L.vertices) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
      (C v).space ∩ (C w).space ∩ (C z).space = ∅ := by
    have hvw' : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
    have hvz' : v.1 ≠ z.1 := fun h => hvz (Subtype.ext h)
    have hwz' : w.1 ≠ z.1 := fun h => hwz (Subtype.ext h)
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨hxv, hxw⟩, hxz⟩
    have hedge (y : L.vertices) (hvy : v.1 ≠ y.1) (hxy : x ∈ (C y).space) :
        {v.1, y.1} ∈ L.faces := by
      by_contra he
      have hx : x ∈ (C v).space ∩ (C y).space := ⟨hxv, hxy⟩
      rw [graphDualCell_space_inter_eq_empty K L hLK hcard v.2 y.2 hvy he] at hx
      exact hx
    have hew := hedge w hvw' hxw
    have hez := hedge z hvz' hxz
    have hne : ({v.1, w.1} : Finset E) ≠ {v.1, z.1} := by
      intro heq
      have hw : w.1 ∈ ({v.1, z.1} : Finset E) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w.1)
      rcases Finset.mem_insert.mp hw with hw | hw
      · exact hvw' hw.symm
      · exact hwz' (Finset.mem_singleton.mp hw)
    exact disjoint_left.mp (disjoint_splittingDisk_space K (hLK hew) (hLK hez) hne
      ((Finset.card_pair hvw').trans (Finset.card_pair hvz').symm))
      ((graphDualCell_space_inter K L hLK hcard hvw' hew).subset ⟨hxv, hxw⟩)
      ((graphDualCell_space_inter K L hLK hcard hvz' hez).subset ⟨hxv, hxz⟩)
  obtain ⟨R, -, hR, hRspace, -⟩ := exists_isPLBall_complement_of_finite_boundary_ball_family
    K hK C hC hCK hB hI htriple Finset.univ
  have hcover : (⋃ v : L.vertices, (C v).space) = (derivedNeighborhood K L).space := by
    change (⋃ v : L.vertices, (graphDualCell K L v.1).space) = _
    rw [iUnion_subtype]
    exact iUnion_graphDualCell_space K L hLK
  simpa only [Finset.mem_univ, iUnion_true, hcover, hRspace] using hR

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}

open Classical in
theorem isPLBall_closure_tetrahedron_sdiff_graph_derivedNeighborhood_of_subdivision
    {T T' : LocallyFinitePLPieceIn E 3 M U}
    (hsub : IsSubdivision T'.complex T.complex) (hmap : T'.map = T.map)
    (t : SimplexIndex T 4) :
    IsPLBall 3 (closure (convexHull ℝ (t.1 : Set E) \
      (derivedNeighborhood T'.complex
        (restrict T'.complex (T'.map ⁻¹' graphSkeletonSpace T))).space)) := by
  classical
  let S₀ := simplexComplex t.1 (T.complex.indep t.2.1)
  let B₀ := simplexBoundary t.1 (T.complex.indep t.2.1)
  let S := restrict T'.complex (convexHull ℝ (t.1 : Set E))
  let L₀ := restrict T.complex (T.map ⁻¹' graphSkeletonSpace T)
  let L := restrict T'.complex (T'.map ⁻¹' graphSkeletonSpace T)
  let G := restrict L S.space
  have hS₀space : S₀.space = convexHull ℝ (t.1 : Set E) :=
    simplexComplex_space _ _ (T.complex.nonempty_of_mem_faces t.2.1)
  have hS₀K : S₀.faces ⊆ T.complex.faces :=
    fun _ ht => T.complex.down_closed t.2.1 ht.2 ht.1
  have hSsub : IsSubdivision S S₀ := by
    simpa only [hS₀space] using hsub.restrict S₀ hS₀K
  have hSspace : S.space = convexHull ℝ (t.1 : Set E) := hSsub.space_eq.trans hS₀space
  have hS₀ : IsPLBall 3 S₀.space := hS₀space.symm ▸
    isPLBall_convexHull_of_affineIndependent t.1 (T.complex.indep t.2.1) t.2.2
  have hS : IsPLBall 3 S.space := hSsub.space_eq.symm ▸ hS₀
  let _ : Finite S₀.faces := (simplexComplex_faces_finite _ _).to_subtype
  let _ : Finite S.faces := (T'.restrict_faces_finite_of_isCompact
    (t.1.finite_toSet.isCompact_convexHull ℝ)
      ((T.complex.convexHull_subset_space t.2.1).trans hsub.space_eq.symm.subset)).to_subtype
  have hSbd : (boundaryComplex 3 S).space = B₀.space := by
    rw [boundaryComplex_space_of_isSubdivision S₀ S hS₀.isCombinatorialManifoldWithBoundary
      hSsub, show boundaryComplex 3 S₀ = B₀ from
        boundaryComplex_simplexComplex (T.complex.indep t.2.1) t.2.2]
  have hcore := isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap
  have hGS : G.faces ⊆ S.faces := fun f hf =>
    ((mem_restrict_faces_iff_of_faces_subset T'.complex L S
      (restrict_faces_subset _ _) (restrict_faces_subset _ _)).mp hf).2
  have hGB : G.faces ⊆ (boundaryComplex 3 S).faces := by
    intro f hf
    have hfS := hGS hf
    have hcen : f.centroid ℝ id ∈ convexHull ℝ (f : Set E) :=
      f.centroid_mem_convexHull (T'.complex.nonempty_of_mem_faces hfS.1)
    have hxL : f.centroid ℝ id ∈ L₀.space :=
      hcore.space_eq ▸ L.convexHull_subset_space hf.1 hcen
    obtain ⟨q, hq, hxq⟩ := L₀.mem_space_iff.mp hxL
    obtain ⟨hqK, hqcard⟩ := (mem_restrict_preimage_graphSkeletonSpace_iff T).mp hq
    have hxqt : f.centroid ℝ id ∈ convexHull ℝ ((q ∩ t.1 : Finset E) : Set E) := by
      rw [Finset.coe_inter, ← T.complex.convexHull_inter_convexHull hqK t.2.1]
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
      (centroid_mem_openSimplex (T'.complex.nonempty_of_mem_faces hfS.1))
    rw [hSbd]
    exact B₀.convexHull_subset_space hqB hxqt
  have hGcard : ∀ f ∈ G.faces, f.card ≤ 2 := fun _ hf =>
    hcore.card_le (fun q hq => ((mem_restrict_preimage_graphSkeletonSpace_iff T).mp hq).2) hf.1
  have hres : closure (convexHull ℝ (t.1 : Set E) \ (derivedNeighborhood T'.complex L).space) =
      closure (S.space \ (derivedNeighborhood S G).space) := by
    congr 1
    rw [show G = restrict L S.space from rfl,
      derivedNeighborhood_restrict_core_eq T'.complex S L
        (restrict_faces_subset _ _) (restrict_faces_subset _ _),
      ← derivedNeighborhood_space_inter_subcomplex T'.complex S L (restrict_faces_subset _ _),
      hSspace]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hres]
  exact isPLBall_closure_sdiff_derivedNeighborhood_boundary_graph S G hS hGB hGcard

theorem exists_isPLCellOn_graphResidualTetrahedron
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
    [T2Space M] {T T' : LocallyFinitePLPieceIn Ea 3 M U}
    (hsub : IsSubdivision T'.complex T.complex) (hmap : T'.map = T.map)
    (t : SimplexIndex T 4) :
    ∃ B, IsPLCellOn 3 (graphResidualCell T T' t.1) B := by
  classical
  let N := (derivedNeighborhood T'.complex
    (restrict T'.complex (T'.map ⁻¹' graphSkeletonSpace T))).space
  have hball := isPLBall_closure_tetrahedron_sdiff_graph_derivedNeighborhood_of_subdivision
    hsub hmap t
  have hcl : closure (convexHull ℝ (t.1 : Set Ea) \ N) ⊆ convexHull ℝ (t.1 : Set Ea) :=
    closure_minimal sdiff_subset (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨B, hB⟩ := T'.exists_isPLCellOn_image
    (hcl.trans ((T.complex.convexHull_subset_space t.2.1).trans hsub.space_eq.symm.subset))
    (by omega) hball
  rw [image_closure_sdiff_derivedNeighborhood_eq_graphResidualCell hsub hmap t.2.1] at hB
  exact ⟨B, hB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
