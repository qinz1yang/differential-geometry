module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Circle

theorem sq_eq_one_or_neg_one {ε : Circle} (hε : ε ^ 4 = 1) :
    (ε : ℂ) ^ 2 = 1 ∨ (ε : ℂ) ^ 2 = -1 := by
  have h4 : ((ε : ℂ) ^ 2) ^ 2 = 1 ^ 2 := by
    rw [← pow_mul, one_pow, ← Circle.coe_pow, hε, Circle.coe_one]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h4

end Circle
