module

public import Mathlib.Algebra.Group.Hom.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Algebra.Group

theorem mul_comm_of_surjective_monoidHom {A B : Type*} [Monoid A] [Monoid B] (f : A →* B)
    (hf : Function.Surjective f) (hA : ∀ x y : A, x * y = y * x) (x y : B) :
    x * y = y * x := by
  obtain ⟨x, rfl⟩ := hf x
  obtain ⟨y, rfl⟩ := hf y
  rw [← map_mul, hA, map_mul]

end DifferentialGeometry.Algebra.Group
