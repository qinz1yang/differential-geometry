module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option autoImplicit false

namespace Complex

theorem sub_ne_zero_of_sq_sub_sq_ne_zero {p : ℂ × ℂ} (hab : p.1 ^ 2 - p.2 ^ 2 ≠ 0) :
    p.1 - p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 :=
  ⟨fun h => hab (by rw [sq_sub_sq, h, mul_zero]), fun h => hab (by rw [sq_sub_sq, h, zero_mul])⟩

end Complex
