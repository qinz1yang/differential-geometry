module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Submodule.Ker

@[expose] public section

set_option autoImplicit false

namespace LinearMap

theorem ker_comp_eq_of_left_inverse {R X F G : Type*} [Semiring R] [AddCommMonoid X]
    [AddCommMonoid F] [AddCommMonoid G] [Module R X] [Module R F] [Module R G]
    (A : X →ₗ[R] F) (B : F →ₗ[R] G) (Λ : G →ₗ[R] F) (h : Λ.comp (B.comp A) = A) :
    LinearMap.ker (B.comp A) = LinearMap.ker A := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro hx
    have := congrArg (fun T : X →ₗ[R] F => T x) h
    simp only [LinearMap.comp_apply, hx, map_zero] at this
    exact this.symm
  · intro hx
    rw [hx, map_zero]

end LinearMap
