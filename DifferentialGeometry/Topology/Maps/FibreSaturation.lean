module

public import Mathlib.Data.Set.Operations

@[expose] public section

set_option autoImplicit false

namespace Set

namespace BijOn

theorem image_of_fibre_preserving {A B : Type*} {f : A → B} {t : A → A} {s : Set A} {v : Set B}
    {φ : B → A} (hbij : BijOn f s v) (hinv : InvOn φ f s v) (hmaps : MapsTo φ v s)
    (hret : ∀ w, f (t w) = f w) :
    BijOn f (t '' s) v ∧ InvOn (t ∘ φ) f (t '' s) v ∧ MapsTo (t ∘ φ) v (t '' s) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [hret]
    exact hbij.1 hw
  · rintro _ ⟨w₀, hw₀, rfl⟩ _ ⟨w₁, hw₁, rfl⟩ h
    rw [hret, hret] at h
    exact congrArg t (hbij.2.1 hw₀ hw₁ h)
  · intro a ha
    obtain ⟨w, hw, hwa⟩ := hbij.2.2 ha
    exact ⟨t w, ⟨w, hw, rfl⟩, (hret w).trans hwa⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact congrArg t ((congrArg φ (hret w)).trans (hinv.1 hw))
  · intro a ha
    exact (hret (φ a)).trans (hinv.2 ha)
  · intro a ha
    exact ⟨φ a, hmaps ha, rfl⟩

end BijOn

end Set
