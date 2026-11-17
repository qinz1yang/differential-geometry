module

public import Mathlib.GroupTheory.PushoutI

@[expose] public section

set_option autoImplicit false

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Monoid (G i)] [Monoid H]
  {φ : ∀ i, H →* G i}

theorem base_surjective (hφ : ∀ i, Function.Surjective (φ i)) :
    Function.Surjective (Monoid.PushoutI.base φ) := by
  intro x
  induction x using Monoid.PushoutI.induction_on with
  | of i g =>
    obtain ⟨h, rfl⟩ := hφ i g
    exact ⟨h, (Monoid.PushoutI.of_apply_eq_base φ i h).symm⟩
  | base h => exact ⟨h, rfl⟩
  | mul x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ a b⟩

theorem commutative_of_surjective (hH : ∀ x y : H, x * y = y * x)
    (hφ : ∀ i, Function.Surjective (φ i)) (a b : Monoid.PushoutI φ) : a * b = b * a := by
  obtain ⟨x, rfl⟩ := base_surjective hφ a
  obtain ⟨y, rfl⟩ := base_surjective hφ b
  rw [← map_mul, hH, map_mul]

theorem of_surjective (hφ : ∀ i, Function.Surjective (φ i)) (i : ι) :
    Function.Surjective (Monoid.PushoutI.of (φ := φ) i) := by
  intro x
  obtain ⟨h, rfl⟩ := base_surjective hφ x
  exact ⟨φ i h, Monoid.PushoutI.of_apply_eq_base φ i h⟩

end Monoid.PushoutI
