module

public import Mathlib.Topology.LocalAtTarget
public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemoval

public section

set_option autoImplicit false
open Set

namespace DifferentialGeometry.Topology

theorem relative_frontier_image_of_saturated_closed_union {A Y I : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] (f : A → Y) (B : Set Y) (D : I → Set A)
    (hfib : ∀ w ∈ B, f ⁻¹' {w} ⊆ interior (⋃ k, D k) ∨
      f ⁻¹' {w} ⊆ (interior (⋃ k, D k))ᶜ)
    (hZc : IsClosed (f '' ⋃ k, D k))
    (honto : ∀ w ∈ B, ∃ p, f p = w)
    (hmap : IsClosedMap (B.restrictPreimage f))
    (hDclosed : ∀ k, IsClosed (D k)) :
    let Z := ⋃ k, D k
    let C := f '' ((interior Z)ᶜ ∩ f ⁻¹' B)
    (interior Z)ᶜ ∩ f ⁻¹' B = f ⁻¹' B ∩ f ⁻¹' C ∧
      C ⊆ B ∧
      IsClosed (Subtype.val ⁻¹' C : Set B) ∧
      B \ f '' Z ⊆ Subtype.val '' interior (Subtype.val ⁻¹' C : Set B) ∧
      C \ Subtype.val '' interior (Subtype.val ⁻¹' C : Set B) ⊆
        ⋃ k, f '' (frontier (D k) ∩ f ⁻¹' B) := by
  let Z := ⋃ k, D k
  let C := f '' ((interior Z)ᶜ ∩ f ⁻¹' B)
  have hsat : ∀ p q : A, f p ∈ B → f p = f q →
      (p ∈ (interior Z)ᶜ ↔ q ∈ (interior Z)ᶜ) := by
    intro p q hp hpq
    have hpF : p ∈ f ⁻¹' {f p} := rfl
    have hqF : q ∈ f ⁻¹' {f p} := hpq.symm
    rcases hfib (f p) hp with h | h
    · exact ⟨fun h' => absurd (h hpF) h', fun h' => absurd (h hqF) h'⟩
    · exact ⟨fun _ => h hqF, fun _ => h hpF⟩
  have hCB : C ⊆ B := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact hp
  have hBZ : B \ f '' Z ⊆ C := by
    rintro w ⟨hw, hwZ⟩
    obtain ⟨p, hpw⟩ := honto w hw
    exact ⟨p, ⟨fun hpi => hwZ ⟨p, interior_subset hpi, hpw⟩,
      (by change f p ∈ B; rw [hpw]; exact hw)⟩, hpw⟩
  have hrel : B \ f '' Z ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' C : Set B) := by
    intro w hw
    exact mem_image_interior_preimage_val_iff.mpr
      ⟨hw.1, (f '' Z)ᶜ, hZc.isOpen_compl, hw.2, fun y hy => hBZ ⟨hy.2, hy.1⟩⟩
  refine ⟨?_, hCB, ?_, hrel, ?_⟩
  · ext p
    constructor
    · rintro ⟨hp, hpU⟩
      exact ⟨hpU, p, ⟨hp, hpU⟩, rfl⟩
    · rintro ⟨hpU, q, ⟨hq, hqU⟩, hqp⟩
      exact ⟨(hsat q p hqU hqp).mp hq, hpU⟩
  · have hcl : IsClosed {x : f ⁻¹' B | (x : A) ∈ (interior Z)ᶜ} :=
      isOpen_interior.isClosed_compl.preimage continuous_subtype_val
    have himage : (Subtype.val ⁻¹' C : Set B) =
        B.restrictPreimage f '' {x : f ⁻¹' B | (x : A) ∈ (interior Z)ᶜ} := by
      ext ⟨w, hw⟩
      constructor
      · rintro ⟨p, ⟨hp, hpX⟩, hpw⟩
        exact ⟨⟨p, hpX⟩, hp, Subtype.ext hpw⟩
      · rintro ⟨⟨p, hpX⟩, hp, hpw⟩
        exact ⟨p, ⟨hp, hpX⟩, congrArg Subtype.val hpw⟩
    rw [himage]
    exact hmap _ hcl
  · rintro w ⟨hw3, hwrel⟩
    have hwZ : w ∈ f '' Z := by
      by_contra h
      exact hwrel (hrel ⟨hCB hw3, h⟩)
    obtain ⟨q₁, ⟨hq₁, hq₁U⟩, rfl⟩ := hw3
    obtain ⟨q₂, hq₂, hq₂w⟩ := hwZ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq₂
    have hq₂c : q₂ ∈ (interior Z)ᶜ := (hsat q₁ q₂ hq₁U hq₂w.symm).mp hq₁
    have hq₂F : q₂ ∈ frontier (D k) := by
      rw [(hDclosed k).frontier_eq]
      exact ⟨hk, fun hint => hq₂c (interior_mono (subset_iUnion D k) hint)⟩
    exact mem_iUnion.mpr ⟨k, q₂,
      ⟨hq₂F, (by change f q₂ ∈ B; rw [hq₂w]; exact hq₁U)⟩, hq₂w⟩

end DifferentialGeometry.Topology
