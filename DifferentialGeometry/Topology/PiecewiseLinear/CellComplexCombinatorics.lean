/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Logic.Relation
public import DifferentialGeometry.Topology.PiecewiseLinear.EulerPolyhedra

@[expose] public section

section CellFaceRecognition

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Λ M : Type*} {step : Λ → Λ → Prop} {dim : Λ → ℕ} {tc tcBd : Λ → Set M}

theorem eq_or_dim_lt_of_reflTransGen (hdim : ∀ m l, step m l → dim m < dim l) {m l : Λ}
    (h : Relation.ReflTransGen step m l) : m = l ∨ dim m < dim l := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases ih with rfl | hlt
    · exact Or.inr (hdim _ _ hbc)
    · exact Or.inr (hlt.trans (hdim _ _ hbc))

theorem subset_of_reflTransGen_of_step (hstep : ∀ m l, step m l → tc m ⊆ tcBd l)
    (hsub : ∀ l, tcBd l ⊆ tc l) {m l : Λ} (h : Relation.ReflTransGen step m l) :
    tc m ⊆ tc l := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ hbc ih => exact ih.trans ((hstep _ _ hbc).trans (hsub _))

theorem exists_reflTransGen_mem_sdiff_boundary (hdim : ∀ m l, step m l → dim m < dim l)
    (hbd : ∀ l, tcBd l ⊆ ⋃ m, ⋃ (_ : step m l), tc m) (l : Λ) {y : M} (hy : y ∈ tc l) :
    ∃ k, Relation.ReflTransGen step k l ∧ y ∈ tc k ∧ y ∉ tcBd k := by
  suffices key : ∀ n, ∀ l, dim l = n → y ∈ tc l →
      ∃ k, Relation.ReflTransGen step k l ∧ y ∈ tc k ∧ y ∉ tcBd k from key _ l rfl hy
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hyl
    by_cases hyb : y ∈ tcBd l
    · obtain ⟨m, hml, hym⟩ := mem_iUnion₂.mp (hbd l hyb)
      obtain ⟨k, hk, hyk, hyk'⟩ := ih (dim m) (hl ▸ hdim m l hml) m rfl hym
      exact ⟨k, hk.tail hml, hyk, hyk'⟩
    · exact ⟨l, Relation.ReflTransGen.refl, hyl, hyb⟩

theorem boundary_eq_and_inter_eq_of_step {F : Λ → Set Λ}
    (hF : ∀ l m, m ∈ F l ↔ Relation.ReflTransGen step m l)
    (hdim : ∀ m l, step m l → dim m < dim l) (hstep : ∀ m l, step m l → tc m ⊆ tcBd l)
    (hbd : ∀ l, tcBd l ⊆ ⋃ m, ⋃ (_ : step m l), tc m) (hsub : ∀ l, tcBd l ⊆ tc l)
    (hmeet : ∀ k k', k ≠ k' → tc k ∩ tc k' ⊆ tcBd k ∪ tcBd k') :
    (∀ l, tcBd l = ⋃ m ∈ F l \ {l}, tc m) ∧ ∀ l m, tc l ∩ tc m = ⋃ k ∈ F l ∩ F m, tc k := by
  refine ⟨fun l => Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun m hm => ?_),
    fun l m => Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun k hk => ?_)⟩
  · obtain ⟨m, hml, hym⟩ := mem_iUnion₂.mp (hbd l hy)
    refine mem_iUnion₂.mpr ⟨m, ⟨(hF l m).mpr (Relation.ReflTransGen.single hml),
      fun h => ?_⟩, hym⟩
    rw [mem_singleton_iff] at h
    subst h
    exact lt_irrefl _ (hdim _ _ hml)
  · obtain ⟨hml, hne⟩ := hm
    rcases Relation.ReflTransGen.cases_tail ((hF l m).mp hml) with h | ⟨c, hmc, hcl⟩
    · exact absurd (mem_singleton_iff.mpr h.symm) hne
    · exact (subset_of_reflTransGen_of_step hstep hsub hmc).trans (hstep c l hcl)
  · obtain ⟨k, hkl, hyk, hyk'⟩ := exists_reflTransGen_mem_sdiff_boundary hdim hbd l hy.1
    obtain ⟨k', hkm, hyk'', hyk'''⟩ := exists_reflTransGen_mem_sdiff_boundary hdim hbd m hy.2
    by_cases hkk : k = k'
    · subst hkk
      exact mem_iUnion₂.mpr ⟨k, ⟨(hF l k).mpr hkl, (hF m k).mpr hkm⟩, hyk⟩
    · rcases hmeet k k' hkk ⟨hyk, hyk''⟩ with h | h
      · exact absurd h hyk'
      · exact absurd h hyk'''
  · exact subset_inter (subset_of_reflTransGen_of_step hstep hsub ((hF l k).mp hk.1))
      (subset_of_reflTransGen_of_step hstep hsub ((hF m k).mp hk.2))

end DifferentialGeometry.Topology.PiecewiseLinear

end CellFaceRecognition

section EulerCellOperations

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.SimplicialComplex

structure OpenCellProfile where
  vertices : ℕ
  edges : ℕ
  faces : ℕ

namespace OpenCellProfile

def eulerChar (C : OpenCellProfile) : ℤ := C.vertices - C.edges + C.faces

inductive Operation where
  | alpha
  | beta
  | gamma
  | delta

def apply (C : OpenCellProfile) : Operation → OpenCellProfile
  | .alpha => ⟨C.vertices + 1, C.edges + 1, C.faces⟩
  | .beta => ⟨C.vertices + 1, C.edges + 1, C.faces⟩
  | .gamma => ⟨C.vertices, C.edges + 1, C.faces + 1⟩
  | .delta => ⟨C.vertices, C.edges + 1, C.faces + 1⟩

theorem eulerChar_apply (C : OpenCellProfile) (o : Operation) :
    eulerChar (apply C o) = eulerChar C := by
  cases o <;> simp [apply, eulerChar] <;> omega

def applyOperations : OpenCellProfile → List Operation → OpenCellProfile
  | C, [] => C
  | C, o :: ops => applyOperations (apply C o) ops

theorem eulerChar_applyOperations (C : OpenCellProfile) (ops : List Operation) :
    eulerChar (applyOperations C ops) = eulerChar C := by
  induction ops generalizing C with
  | nil => rfl
  | cons o ops ih => rw [applyOperations, ih, eulerChar_apply]

def IsRefinement (C' C : OpenCellProfile) : Prop :=
  ∃ ops : List Operation, applyOperations C ops = C'

theorem eulerChar_eq_of_isRefinement {C' C : OpenCellProfile} (h : IsRefinement C' C) :
    eulerChar C' = eulerChar C := by
  obtain ⟨ops, rfl⟩ := h
  exact eulerChar_applyOperations C ops

end OpenCellProfile

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def simplicialOpenCellProfile
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] : OpenCellProfile where
  vertices := (facesOfCard K.toPreAbstractSimplicialComplex 1).card
  edges := (facesOfCard K.toPreAbstractSimplicialComplex 2).card
  faces := (facesOfCard K.toPreAbstractSimplicialComplex 3).card

theorem simplicialOpenCellProfile_eulerChar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hd : ∀ s ∈ K.faces, s.card ≤ 3) :
    (simplicialOpenCellProfile K).eulerChar = eulerChar K := by
  rw [eulerChar, faceEulerChar_eq_of_card_le_three K.toPreAbstractSimplicialComplex hd]
  rfl

open Classical in
theorem eulerChar_eq_of_faces_eq
    (K L : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite L.faces] (hfaces : K.faces = L.faces) :
    eulerChar K = eulerChar L := by
  apply faceEulerChar_congr
  ext s
  rw [hfaces]

open Classical in
theorem eulerChar_eq_add_sub_of_faces_union
    (M K L : Geometry.SimplicialComplex ℝ E)
    [Finite M.faces] [Finite K.faces] [Finite L.faces]
    (hfaces : M.faces = K.faces ∪ L.faces) :
    eulerChar M = eulerChar K + eulerChar L - eulerChar (intersectionComplex K L) := by
  have hM : M.toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex ⊔ L.toPreAbstractSimplicialComplex := by
    ext s
    change s ∈ M.faces ↔ s ∈ K.faces ∪ L.faces
    rw [hfaces]
  have hI : (intersectionComplex K L).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex ⊓ L.toPreAbstractSimplicialComplex := by
    ext s
    rfl
  have hEuler := faceEulerChar_sup_add_faceEulerChar_inf
    K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex
  have hMchar := faceEulerChar_congr hM
  have hIchar := faceEulerChar_congr hI
  unfold eulerChar
  rw [hMchar, hIchar]
  omega

open Classical in
theorem eulerChar_eq_zero_of_faces_eq_empty
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hfaces : K.faces = ∅) : eulerChar K = 0 := by
  have hK : K.toPreAbstractSimplicialComplex =
      (⊥ : PreAbstractSimplicialComplex E) := by
    ext s
    change s ∈ K.faces ↔ False
    rw [hfaces]
    simp
  unfold eulerChar
  exact (faceEulerChar_congr hK).trans faceEulerChar_bot

open Classical in
theorem eulerChar_eq_add_of_faces_disjoint_union
    (M K L : Geometry.SimplicialComplex ℝ E)
    [Finite M.faces] [Finite K.faces] [Finite L.faces]
    (hfaces : M.faces = K.faces ∪ L.faces) (hdisjoint : Disjoint K.faces L.faces) :
    eulerChar M = eulerChar K + eulerChar L := by
  have hI : (intersectionComplex K L).faces = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp hdisjoint
  rw [eulerChar_eq_add_sub_of_faces_union M K L hfaces,
    eulerChar_eq_zero_of_faces_eq_empty (intersectionComplex K L) hI, sub_zero]

open Classical in
theorem eulerChar_eq_add_of_faces_union_of_isPLSphere_one
    [FiniteDimensional ℝ E]
    (M K L : Geometry.SimplicialComplex ℝ E)
    [Finite M.faces] [Finite K.faces] [Finite L.faces]
    (hfaces : M.faces = K.faces ∪ L.faces)
    (hinter : IsPLSphere 1 (intersectionComplex K L).space) :
    eulerChar M = eulerChar K + eulerChar L := by
  rw [eulerChar_eq_add_sub_of_faces_union M K L hfaces,
    eulerChar_of_isPLSphere_one (intersectionComplex K L) hinter, sub_zero]

end DifferentialGeometry.Topology.PiecewiseLinear

end EulerCellOperations
