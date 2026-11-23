/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryFacets
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.PushProperty
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplement

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mem_boundaryComplex_iff_of_delete_facet [dE : DecidableEq E] {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hL : IsCombinatorialManifoldWithBoundary (n + 1) L) (hLK : L.faces ⊆ K.faces)
    {t : Finset E} (ht : t ∈ K.faces) (htcard : t.card = n + 2)
    (hdelete : ∀ u ∈ K.faces, u.card = n + 2 → (u ∈ L.faces ↔ u ≠ t))
    {s : Finset E} (hscard : s.card = n + 1) :
    s ∈ (boundaryComplex (n + 1) L).faces ↔ s ∈ K.faces ∧
      if s ⊆ t then s ∉ (boundaryComplex (n + 1) K).faces
      else s ∈ (boundaryComplex (n + 1) K).faces := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  by_cases hs : s ∈ K.faces
  · simp only [hs, true_and]
    rw [hL.mem_boundaryComplex_iff_unique_coface L hscard,
      hK.mem_boundaryComplex_iff_unique_coface K hscard]
    have hcoface (w : E) :
        (w ∉ s ∧ insert w s ∈ L.faces) ↔
          w ∉ s ∧ insert w s ∈ K.faces ∧ insert w s ≠ t := by
      constructor
      · rintro ⟨hws, hw⟩
        exact ⟨hws, hLK hw, (hdelete _ (hLK hw) (by
          rw [Finset.card_insert_of_notMem hws, hscard])).mp hw⟩
      · rintro ⟨hws, hw, hwt⟩
        exact ⟨hws, (hdelete _ hw (by rw [Finset.card_insert_of_notMem hws, hscard])).mpr hwt⟩
    by_cases hst : s ⊆ t
    · rw [ite_eq_left hst]
      obtain ⟨a, has, hat⟩ := Finset.exists_eq_insert_iff.mpr ⟨hst, by omega⟩
      have haV : a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := ⟨has, hat.symm ▸ ht⟩
      have heq : {w | w ∉ s ∧ insert w s ∈ L.faces} =
          {w | w ∉ s ∧ insert w s ∈ K.faces} \ {a} := by
        ext w
        simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff, hcoface]
        by_cases hws : w ∈ s
        · simp only [hws, not_true_eq_false, false_and]
        · constructor
          · rintro ⟨hw, hwK, hwt⟩
            exact ⟨⟨hw, hwK⟩, fun hwa => hwt (hwa.symm ▸ hat)⟩
          · rintro ⟨⟨hw, hwK⟩, hwa⟩
            exact ⟨hw, hwK, fun hwt => hwa ((Finset.insert_inj hws).mp (hwt.trans hat.symm))⟩
      rw [heq]
      rcases hK.codimension_one_cofaces K hs hscard with ⟨b, hb⟩ | ⟨b, c, hbc, hV⟩
      · have hab : a = b := by simpa only [hb, mem_singleton_iff] using haV
        subst b
        rw [hb]
        simp
      · have ha : a = b ∨ a = c := by simpa only [hV, mem_insert_iff, mem_singleton_iff] using haV
        have hnot : ¬∃ z, ({b, c} : Set E) = {z} := by
          rintro ⟨z, hz⟩
          have hbz : b = z := by
            have hmem : b ∈ ({b, c} : Set E) := mem_insert b {c}
            simpa only [hz, mem_singleton_iff] using hmem
          have hcz : c = z := by
            have hmem : c ∈ ({b, c} : Set E) := mem_insert_of_mem b (mem_singleton c)
            simpa only [hz, mem_singleton_iff] using hmem
          exact hbc (hbz.trans hcz.symm)
        rw [hV]
        refine ⟨fun _ => hnot, fun _ => ?_⟩
        rcases ha with rfl | rfl
        · refine ⟨c, ?_⟩
          ext x
          simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          aesop
        · refine ⟨b, ?_⟩
          ext x
          simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          aesop
    · rw [ite_eq_right hst]
      have heq : {w | w ∉ s ∧ insert w s ∈ L.faces} =
          {w | w ∉ s ∧ insert w s ∈ K.faces} := by
        ext w
        simp only [mem_ofPred_eq, hcoface]
        have hwt : insert w s ≠ t := fun h => hst (h ▸ Finset.subset_insert w s)
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hwt⟩⟩
      rw [heq]
  · simp only [hs, false_and, iff_false]
    exact fun h => hs (hLK (boundaryComplex_faces_subset (n + 1) L h))

theorem boundaryComplex_space_of_delete_facet [dE : DecidableEq E] {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall (n + 1) K.space) (hL : IsPLBall (n + 1) L.space)
    (hLK : L.faces ⊆ K.faces) {t : Finset E} (ht : t ∈ K.faces) (htcard : t.card = n + 2)
    (hdelete : ∀ u ∈ K.faces, u.card = n + 2 → (u ∈ L.faces ↔ u ≠ t)) :
    (boundaryComplex (n + 1) L).space =
      closure ((boundaryComplex (n + 1) K).space \ convexHull ℝ (t : Set E)) ∪
        closure ((simplexBoundary t (K.indep ht)).space \ (boundaryComplex (n + 1) K).space) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let B := boundaryComplex (n + 1) K
  let B' := boundaryComplex (n + 1) L
  let T := simplexBoundary t (K.indep ht)
  have hBfin : Finite B.faces := (boundaryComplex_faces_finite (n + 1) K).to_subtype
  have hB'fin : Finite B'.faces := (boundaryComplex_faces_finite (n + 1) L).to_subtype
  have hTfin : Finite T.faces := (simplexBoundary_faces_finite t (K.indep ht)).to_subtype
  have hB := isPLSphere_boundaryComplex_space_of_isPLBall (n := n) K hK
  have hB' := isPLSphere_boundaryComplex_space_of_isPLBall (n := n) L hL
  have hT : IsPLSphere n T.space := by
    let M := simplexComplex t (K.indep ht)
    have hMfin : Finite M.faces := (simplexComplex_faces_finite t (K.indep ht)).to_subtype
    have hM : IsPLBall (n + 1) M.space := by
      rw [show M.space = convexHull ℝ (t : Set E) from
        simplexComplex_space t (K.indep ht) (K.nonempty_of_mem_faces ht)]
      exact isPLBall_convexHull_of_affineIndependent t (K.indep ht) htcard
    have h := isPLSphere_boundaryComplex_space_of_isPLBall (n := n) M hM
    rwa [show M = simplexComplex t (K.indep ht) from rfl,
      boundaryComplex_simplexComplex (K.indep ht) htcard] at h
  have hTK : T.faces ⊆ K.faces := fun s hs => K.down_closed ht hs.1 hs.2.1
  have hmem {s : Finset E} (hscard : s.card = n + 1) :
      s ∈ B'.faces ↔ s ∈ K.faces ∧ if s ⊆ t then s ∉ B.faces else s ∈ B.faces :=
    mem_boundaryComplex_iff_of_delete_facet K L hK.isCombinatorialManifoldWithBoundary
      hL.isCombinatorialManifoldWithBoundary hLK ht htcard hdelete hscard
  change B'.space = closure (B.space \ convexHull ℝ (t : Set E)) ∪ closure (T.space \ B.space)
  rw [closure_space_sdiff_convexHull_eq_subcomplexGeneratedBy K B
      (boundaryComplex_faces_subset (n + 1) K) ht,
    closure_space_sdiff_space_eq_subcomplexGeneratedBy K T B hTK
      (boundaryComplex_faces_subset (n + 1) K), subcomplexGeneratedBy_space,
    subcomplexGeneratedBy_space]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := B'.mem_space_iff.mp hx
    obtain ⟨u, hu, hsu, hucard⟩ := exists_face_superset_card_eq_of_isPLSphere B' hB' hs
    have hxu := convexHull_mono (Finset.coe_subset.mpr hsu) hxs
    obtain ⟨huK, huB⟩ := (hmem hucard).mp hu
    by_cases hut : u ⊆ t
    · have huT : u ∈ T.faces := ⟨hut, K.nonempty_of_mem_faces huK, fun heq => by
        have hc := congrArg Finset.card heq
        omega⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨u, ⟨huT, by
        change u ∉ B.faces
        simpa only [ite_eq_left hut] using huB⟩, hxu⟩)
    · exact Or.inl (mem_iUnion₂.mpr ⟨u, ⟨by simpa only [ite_eq_right hut] using huB, hut⟩, hxu⟩)
  · rintro x (hx | hx)
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨u, hu, hsu, hucard⟩ := exists_face_superset_card_eq_of_isPLSphere B hB hs.1
      have hut : ¬u ⊆ t := fun h => hs.2 (hsu.trans h)
      have huL : u ∈ B'.faces := (hmem hucard).mpr
        ⟨boundaryComplex_faces_subset (n + 1) K hu, by simpa only [ite_eq_right hut] using hu⟩
      exact B'.convexHull_subset_space huL (convexHull_mono (Finset.coe_subset.mpr hsu) hxs)
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨u, hu, hsu, hucard⟩ := exists_face_superset_card_eq_of_isPLSphere T hT hs.1
      have huB : u ∉ B.faces := fun h => hs.2 (B.down_closed h hsu (T.nonempty_of_mem_faces hs.1))
      have huL : u ∈ B'.faces := (hmem hucard).mpr
        ⟨hTK hu, by simpa only [ite_eq_left hu.1] using huB⟩
      exact B'.convexHull_subset_space huL (convexHull_mono (Finset.coe_subset.mpr hsu) hxs)

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_frontier_of_delete_free_tetrahedron
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces] (hK : IsPLBall 3 K.space) (hL : IsPLBall 3 L.space)
    (hLK : L.faces ⊆ K.faces) {t : Finset (EuclideanSpace ℝ (Fin 3))}
    (ht : t ∈ K.faces) (htcard : t.card = 4)
    (hdelete : ∀ u ∈ K.faces, u.card = 4 → (u ∈ L.faces ↔ u ≠ t))
    (hD : IsPLBall 2 (frontier K.space ∩ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))))
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (htU : convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧ h '' frontier K.space = frontier L.space ∧ EqOn h id Uᶜ := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let S := frontier K.space
  let Q := convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))
  let D := S ∩ Q
  let A := closure (S \ D)
  have hQclosed : IsClosed Q := (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hQK : Q ⊆ K.space := K.convexHull_subset_space ht
  have hSQ : D ⊆ frontier Q := by
    rintro x ⟨hxS, hxQ⟩
    exact ⟨subset_closure hxQ, fun hxint => hxS.2 (interior_mono hQK hxint)⟩
  have hS : IsPLSphere 2 S := hK.isPLSphere_frontier
  have hDS : D ⊆ S := inter_subset_left
  have hA : IsPLBall 2 A := hS.isPLBall_closure_sdiff hD hDS
  obtain ⟨f, hf⟩ := hD
  have hJ : D ∩ A = f '' stdSimplexBoundary 2 :=
    hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hf hDS
  have hAS : A ⊆ S := closure_minimal sdiff_subset isClosed_frontier
  have hQA : Q ∩ A ⊆ f '' stdSimplexBoundary 2 := by
    rintro x ⟨hxQ, hxA⟩
    rw [← hJ]
    exact ⟨⟨hAS hxA, hxQ⟩, hxA⟩
  have hdense : A ⊆ closure (A \ Q) := by
    apply closure_mono
    rintro x ⟨hxS, hxD⟩
    exact ⟨subset_closure ⟨hxS, hxD⟩, fun hxQ => hxD ⟨hxS, hxQ⟩⟩
  have hpush : HasPushPropertyAt Q D :=
    (hasPushProperty_convexHull_simplex t (K.indep ht) htcard).2 D ⟨f, hf⟩ hSQ
  obtain ⟨h, hh, -, -, hfix, himage⟩ :=
    hpush.exists_homeomorph_fixed_on_of_inter_subset hf hA.isPolyhedron hQA hdense hU htU
  have hSA : D ∪ A = S := by
    apply Subset.antisymm (union_subset hDS hAS)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hx, hxD⟩)
  rw [hSA] at himage
  have hAeq : A = closure (S \ Q) := by
    apply congrArg closure
    ext x
    simp only [mem_sdiff, mem_inter_iff, D]
    tauto
  have hside : closure (frontier Q \ D) = closure (frontier Q \ S) := by
    apply congrArg closure
    ext x
    constructor
    · rintro ⟨hxQ, hxD⟩
      exact ⟨hxQ, fun hxS => hxD ⟨hxS, hQclosed.frontier_subset hxQ⟩⟩
    · rintro ⟨hxQ, hxS⟩
      exact ⟨hxQ, fun hxD => hxS hxD.1⟩
  have htarget : frontier L.space = A ∪ closure (frontier Q \ D) := by
    have hbd := boundaryComplex_space_of_delete_facet (n := 2) K L hK hL hLK ht htcard hdelete
    rw [← frontier_space_eq_boundaryComplex_space hK.isCombinatorialManifoldWithBoundary,
      ← frontier_space_eq_boundaryComplex_space hL.isCombinatorialManifoldWithBoundary,
      ← frontier_convexHull_eq_simplexBoundary (K.indep ht) (by
        simpa only [finrank_euclideanSpace, Fintype.card_fin] using htcard)] at hbd
    rw [hAeq, hside]
    exact hbd
  refine ⟨h, hh, ?_, hfix⟩
  exact (himage.trans (union_comm _ _)).trans htarget.symm

end DifferentialGeometry.Topology.PiecewiseLinear
