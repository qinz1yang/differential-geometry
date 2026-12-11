module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.Homology.Algebra.Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

private theorem iterate_map_smul (f : M →ₗ[R] M) (k : ℕ) (r : R) (x : M) :
    (f^[k]) (r • x) = r • (f^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, map_smul, ih,
        Function.iterate_succ_apply]

def locallyNilpotentSubmodule (f : M →ₗ[R] M) : Submodule R M where
  carrier := {x | ∃ k : ℕ, (f^[k]) x = 0}
  zero_mem' := ⟨0, rfl⟩
  add_mem' {x y} hx hy := by
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨k + l, ?_⟩
    rw [iterate_map_add]
    have hx' : (f^[k + l]) x = 0 := by
      rw [Nat.add_comm, Function.iterate_add_apply, hk, iterate_map_zero]
    have hy' : (f^[k + l]) y = 0 := by
      rw [Function.iterate_add_apply, hl, iterate_map_zero]
    rw [hx', hy', add_zero]
  smul_mem' r x hx := by
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, ?_⟩
    rw [iterate_map_smul, hk, smul_zero]

@[simp]
theorem mem_locallyNilpotentSubmodule_iff (f : M →ₗ[R] M) (x : M) :
    x ∈ locallyNilpotentSubmodule f ↔ ∃ k : ℕ, (f^[k]) x = 0 :=
  Iff.rfl

theorem isLocallyNilpotent_of_span (f : M →ₗ[R] M) (S : Set M)
    (hspan : Submodule.span R S = ⊤)
    (hS : ∀ x ∈ S, ∃ k : ℕ, (f^[k]) x = 0) :
    ∀ x : M, ∃ k : ℕ, (f^[k]) x = 0 := by
  intro x
  have hle : Submodule.span R S ≤ locallyNilpotentSubmodule f :=
    Submodule.span_le.2 (fun y hy ↦ hS y hy)
  exact hle (by rw [hspan]; exact Submodule.mem_top)

end DifferentialGeometry.Topology.Homology.Algebra.Module.End
