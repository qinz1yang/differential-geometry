module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Closure
public import Mathlib.Data.Set.Subset

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem is_compact_diff_image_interior {Y : Type*} [TopologicalSpace Y] {M : Set Y}
    (hM : IsCompact M) {A : Set Y} :
    IsCompact (M \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M)) := by
  let U : Set M := interior (Subtype.val ⁻¹' A : Set M)
  have hUclosed : IsClosed (Uᶜ) := isOpen_interior.isClosed_compl
  have hUcompact : IsCompact (Uᶜ : Set M) := by
    simpa only [univ_inter] using
      (isCompact_iff_compactSpace.mp hM).isCompact_univ.inter_right hUclosed
  have hcomp : IsCompact (Subtype.val '' (Uᶜ)) :=
    hUcompact.image continuous_subtype_val
  simpa only [Set.image_val_compl] using hcomp

theorem is_compact_diff_rel_interior {Y : Type*} [TopologicalSpace Y] {M A : Set Y}
    (hM : IsCompact M)
    (hA : IsClosed (Subtype.val ⁻¹' A : Set M))
    (hAM : A ⊆ M) :
    IsCompact (M \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M)) ∧
      M = A ∪ (M \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M)) ∧
      A ∩ (M \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M)) =
        Subtype.val '' frontier (Subtype.val ⁻¹' A : Set M) := by
  let B : Set M := Subtype.val ⁻¹' A
  let U : Set M := interior B
  have hBclosed : IsClosed B := hA
  have hAimg : Subtype.val '' B = A := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      exact ⟨⟨x, hAM hx⟩, hx, rfl⟩
  have hunion : B ∪ Uᶜ = (univ : Set M) := by
    ext q
    constructor
    · intro _
      exact mem_univ q
    · intro _
      by_cases hq : q ∈ B
      · exact Or.inl hq
      · exact Or.inr (fun hqi => hq (interior_subset hqi))
  have hinter : B ∩ Uᶜ = frontier B := by
    rw [hBclosed.frontier_eq, Set.sdiff_eq]
  refine ⟨is_compact_diff_image_interior hM, ?_, ?_⟩
  · calc
      M = Subtype.val '' (univ : Set M) := by simp
      _ = Subtype.val '' (B ∪ Uᶜ) := by rw [hunion]
      _ = Subtype.val '' B ∪ Subtype.val '' Uᶜ := image_union _ _ _
      _ = A ∪ (M \ Subtype.val '' U) := by rw [hAimg, Set.image_val_compl]
  · calc
      A ∩ (M \ Subtype.val '' U) =
          (Subtype.val '' B) ∩ (Subtype.val '' Uᶜ) := by
            rw [hAimg, Set.image_val_compl]
      _ = Subtype.val '' (B ∩ Uᶜ) := by
            exact (Set.image_inter Subtype.val_injective).symm
      _ = Subtype.val '' frontier B := by rw [hinter]

end DifferentialGeometry.Topology
