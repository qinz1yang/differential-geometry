/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.EulerPolyhedra
public import DifferentialGeometry.Topology.PiecewiseLinear.CellComplexCombinatorics

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.SimplicialComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem eulerChar_coneComplex {p : E} {L : Geometry.SimplicialComplex ℝ E}
    (h : IsConeBase p L) [Finite L.faces] [Finite (coneComplex h).faces] :
    eulerChar (coneComplex h) = 1 := by
  classical
  have hmemFL : ∀ s : Finset E, s ∈ (Set.toFinite L.faces).toFinset ↔ s ∈ L.faces := by
    intro s
    rw [Set.Finite.mem_toFinset]
  have hpnot : ∀ s ∈ L.faces, p ∉ s := fun _ hs => h.notMem_face hs
  have hcone : (Set.toFinite (coneComplex h).faces).toFinset =
      ((Set.toFinite L.faces).toFinset ∪ {({p} : Finset E)}) ∪
        (Set.toFinite L.faces).toFinset.image (insert p) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, hmemFL,
      Set.Finite.mem_toFinset]
    rw [mem_coneComplex_faces_iff]
    constructor
    · rintro (ht | rfl | ⟨σ, hσ, rfl⟩)
      · exact Or.inl (Or.inl ht)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨σ, hσ, rfl⟩
    · rintro ((ht | rfl) | ⟨σ, hσ, rfl⟩)
      · exact Or.inl ht
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨σ, hσ, rfl⟩)
  have hdisj1 : Disjoint (Set.toFinite L.faces).toFinset ({({p} : Finset E)} :
      Finset (Finset E)) := by
    rw [Finset.disjoint_singleton_right]
    intro hp
    exact hpnot _ ((hmemFL _).mp hp) (Finset.mem_singleton_self p)
  have hdisj2 : Disjoint ((Set.toFinite L.faces).toFinset ∪ {({p} : Finset E)})
      ((Set.toFinite L.faces).toFinset.image (insert p)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨σ, hσ, hσt⟩ := Finset.mem_image.mp ht'
    rcases Finset.mem_union.mp ht with htL | htp
    · exact hpnot _ ((hmemFL _).mp htL) (hσt ▸ Finset.mem_insert_self p σ)
    · rw [Finset.mem_singleton] at htp
      obtain ⟨x, hx⟩ := L.nonempty_of_mem_faces ((hmemFL _).mp hσ)
      have hxmem : x ∈ ({p} : Finset E) := by
        rw [← htp, ← hσt]
        exact Finset.mem_insert_of_mem hx
      exact hpnot _ ((hmemFL _).mp hσ) (Finset.mem_singleton.mp hxmem ▸ hx)
  have hinj : ∀ x ∈ (Set.toFinite L.faces).toFinset, ∀ y ∈ (Set.toFinite L.faces).toFinset,
      insert p x = insert p y → x = y := by
    intro x hx y hy hxy
    have hex : (insert p x).erase p = x := Finset.erase_insert (hpnot _ ((hmemFL _).mp hx))
    have hey : (insert p y).erase p = y := Finset.erase_insert (hpnot _ ((hmemFL _).mp hy))
    rw [← hex, ← hey, hxy]
  have hcard : ∀ s ∈ (Set.toFinite L.faces).toFinset, (insert p s).card = s.card + 1 :=
    fun s hs => Finset.card_insert_of_notMem (hpnot s ((hmemFL s).mp hs))
  have hthird : (∑ s ∈ (Set.toFinite L.faces).toFinset, -(-1 : ℤ) ^ (insert p s).card) +
      ∑ s ∈ (Set.toFinite L.faces).toFinset, -(-1 : ℤ) ^ s.card = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro s hs
    rw [hcard s hs]
    ring
  rw [eulerChar, faceEulerChar]
  change (∑ t ∈ (Set.toFinite (coneComplex h).faces).toFinset, -(-1 : ℤ) ^ t.card) = 1
  rw [hcone, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_image hinj,
    Finset.sum_singleton, Finset.card_singleton]
  linarith

open Classical in
theorem eulerChar_eq_add_one_of_faces_union_coneComplex [FiniteDimensional ℝ E]
    (M A : Geometry.SimplicialComplex ℝ E) {p : E} {L : Geometry.SimplicialComplex ℝ E}
    (h : IsConeBase p L) [Finite M.faces] [Finite A.faces] [Finite L.faces]
    [Finite (coneComplex h).faces]
    (hfaces : M.faces = A.faces ∪ (coneComplex h).faces)
    (hinter : IsPLSphere 1 (intersectionComplex A (coneComplex h)).space) :
    eulerChar M = eulerChar A + 1 := by
  rw [eulerChar_eq_add_of_faces_union_of_isPLSphere_one M A (coneComplex h) hfaces hinter,
    eulerChar_coneComplex h]

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq (E × ℝ)]

theorem capFaces_inter_cross {A L : Geometry.SimplicialComplex ℝ (E × ℝ)} {x₀ : E}
    (h : IsConeBase ((x₀, 1) : E × ℝ) L) (hA : ∀ q ∈ A.space, (q : E × ℝ).2 = 0)
    (hLA : L.faces ⊆ A.faces) {s t : Finset (E × ℝ)} (hs : s ∈ A.faces)
    (ht : t ∈ coneFaces ((x₀, 1) : E × ℝ) L) :
    convexHull ℝ (s : Set (E × ℝ)) ∩ convexHull ℝ (t : Set (E × ℝ)) ⊆
      convexHull ℝ ((s : Set (E × ℝ)) ∩ (t : Set (E × ℝ))) := by
  rcases ht with htL | rfl | ⟨σ, hσ, rfl⟩
  · exact A.inter_subset_convexHull hs (hLA htL)
  · rintro z ⟨hzs, hzp⟩
    rw [Finset.coe_singleton, convexHull_singleton] at hzp
    have hz1 : z.2 = 1 := by rw [hzp]
    have hz0 : z.2 = 0 := hA _ (A.convexHull_subset_space hs hzs)
    rw [hz0] at hz1
    norm_num at hz1
  · rintro z ⟨hzs, hzt⟩
    have hz0 : z.2 = 0 := hA _ (A.convexHull_subset_space hs hzs)
    have hpσ : ((x₀, 1) : E × ℝ) ∉ σ := h.notMem_face hσ
    rcases exists_combo_of_mem_convexHull_insert hpσ hzt with hzp | ⟨w, hw, u, hu0, hu1, hzeq⟩
    · rw [hzp] at hz0
      norm_num at hz0
    · have hw0 : w.2 = 0 := hA _ (A.convexHull_subset_space (hLA hσ) hw)
      have hsnd : z.2 = 1 + u * (w.2 - 1) := by
        rw [hzeq]
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      rw [hz0, hw0] at hsnd
      have hu : u = 1 := by linarith
      rw [hu, one_smul, add_sub_cancel] at hzeq
      have hzσ : z ∈ convexHull ℝ (σ : Set (E × ℝ)) := hzeq ▸ hw
      have hmem := A.inter_subset_convexHull hs (hLA hσ) ⟨hzs, hzσ⟩
      refine convexHull_mono (Set.inter_subset_inter_right _ ?_) hmem
      exact_mod_cast Finset.coe_subset.mpr (Finset.subset_insert ((x₀, 1) : E × ℝ) σ)

noncomputable def capComplex (A L : Geometry.SimplicialComplex ℝ (E × ℝ)) {x₀ : E}
    (h : IsConeBase ((x₀, 1) : E × ℝ) L) (hA : ∀ q ∈ A.space, (q : E × ℝ).2 = 0)
    (hLA : L.faces ⊆ A.faces) : Geometry.SimplicialComplex ℝ (E × ℝ) where
  faces := A.faces ∪ coneFaces ((x₀, 1) : E × ℝ) L
  isRelLowerSet_faces :=
    IsRelLowerSet.union A.isRelLowerSet_faces (coneFaces_isRelLowerSet ((x₀, 1) : E × ℝ) L)
  indep := by
    rintro t (ht | ht)
    · exact A.indep ht
    · exact coneFaces_indep h ht
  inter_subset_convexHull := by
    rintro s t (hs | hs) (ht | ht)
    · exact A.inter_subset_convexHull hs ht
    · exact capFaces_inter_cross h hA hLA hs ht
    · intro z hz
      have hz' : z ∈ convexHull ℝ (t : Set (E × ℝ)) ∩ convexHull ℝ (s : Set (E × ℝ)) :=
        ⟨hz.2, hz.1⟩
      have hmem := capFaces_inter_cross h hA hLA ht hs hz'
      rwa [Set.inter_comm] at hmem
    · exact coneFaces_inter h hs ht

theorem capComplex_faces (A L : Geometry.SimplicialComplex ℝ (E × ℝ)) {x₀ : E}
    (h : IsConeBase ((x₀, 1) : E × ℝ) L) (hA : ∀ q ∈ A.space, (q : E × ℝ).2 = 0)
    (hLA : L.faces ⊆ A.faces) :
    (capComplex A L h hA hLA).faces = A.faces ∪ (coneComplex h).faces := rfl

theorem capComplex_faces_finite (A L : Geometry.SimplicialComplex ℝ (E × ℝ)) {x₀ : E}
    (h : IsConeBase ((x₀, 1) : E × ℝ) L) (hA : ∀ q ∈ A.space, (q : E × ℝ).2 = 0)
    (hLA : L.faces ⊆ A.faces) (hAfin : A.faces.Finite) (hLfin : L.faces.Finite) :
    (capComplex A L h hA hLA).faces.Finite :=
  hAfin.union (coneComplex_faces_finite h hLfin)

end General

section Euler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq (E × ℝ)]

theorem intersectionComplex_capComplex_faces (A L : Geometry.SimplicialComplex ℝ (E × ℝ))
    {x₀ : E} (h : IsConeBase ((x₀, 1) : E × ℝ) L) (hA : ∀ q ∈ A.space, (q : E × ℝ).2 = 0)
    (hLA : L.faces ⊆ A.faces) :
    (intersectionComplex A (coneComplex h)).faces = L.faces := by
  ext σ
  constructor
  · rintro ⟨hσA, hσc⟩
    rcases hσc with hσL | rfl | ⟨τ, hτ, rfl⟩
    · exact hσL
    · have hp : ((x₀, 1) : E × ℝ) ∈ A.space :=
        A.convexHull_subset_space hσA (subset_convexHull ℝ _ (by simp))
      have := hA _ hp
      norm_num at this
    · have hp : ((x₀, 1) : E × ℝ) ∈ A.space :=
        A.convexHull_subset_space hσA
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
      have := hA _ hp
      norm_num at this
  · intro hσ
    exact ⟨hLA hσ, Or.inl hσ⟩

omit [DecidableEq (E × ℝ)] in
theorem space_eq_of_faces_eq {K K' : Geometry.SimplicialComplex ℝ (E × ℝ)}
    (hfaces : K.faces = K'.faces) : K.space = K'.space := by
  ext x
  rw [K.mem_space_iff, K'.mem_space_iff, hfaces]

theorem eulerChar_capComplex [FiniteDimensional ℝ E]
    (A L : Geometry.SimplicialComplex ℝ (E × ℝ)) {x₀ : E}
    (h : IsConeBase ((x₀, 1) : E × ℝ) L) (hA : ∀ q ∈ A.space, (q : E × ℝ).2 = 0)
    (hLA : L.faces ⊆ A.faces) [Finite A.faces] [Finite L.faces]
    [Finite (coneComplex h).faces] [Finite (capComplex A L h hA hLA).faces]
    (hL : IsPLSphere 1 L.space) :
    eulerChar (capComplex A L h hA hLA) = eulerChar A + 1 := by
  refine eulerChar_eq_add_one_of_faces_union_coneComplex _ A h rfl ?_
  rw [space_eq_of_faces_eq (intersectionComplex_capComplex_faces A L h hA hLA)]
  exact hL

end Euler

end DifferentialGeometry.Topology.PiecewiseLinear
