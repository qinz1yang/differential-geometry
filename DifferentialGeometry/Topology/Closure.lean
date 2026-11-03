module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Closure

@[expose] public section

set_option autoImplicit false

namespace Set

theorem not_mem_closure_of_isOpen_of_lt_of_le {X : Type*} [TopologicalSpace X]
    {S : X → ℝ} {O B : Set X} {a b : ℝ} (hO : IsOpen O) (hab : a ≤ b)
    (hlt : ∀ x ∈ O, S x < a) (hle : ∀ x ∈ B, b ≤ S x) {x : X} (hx : x ∈ O) :
    x ∉ closure B := by
  intro hcl
  obtain ⟨p, hpO, hpB⟩ := mem_closure_iff.mp hcl O hO hx
  exact (not_le_of_gt (hlt p hpO)) (hab.trans (hle p hpB))

end Set
