module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem mul_le_one_of_le_div_sq_of_lt_mul_sq {a C tau r age : ℝ}
    (hr : 0 < r) (hC : 0 < C) (hage0 : 0 ≤ age)
    (ha : a ≤ C / r ^ 2) (hage : age < tau * r ^ 2)
    (hCtau : C * tau ≤ 1) : a * age ≤ 1 := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have h1 : a * age ≤ (C / r ^ 2) * age :=
    mul_le_mul_of_nonneg_right ha hage0
  have h2 : (C / r ^ 2) * age ≤ (C / r ^ 2) * (tau * r ^ 2) :=
    mul_le_mul_of_nonneg_left hage.le (div_nonneg hC.le hr2.le)
  have h3 : (C / r ^ 2) * (tau * r ^ 2) = C * tau := by
    field_simp [ne_of_gt hr2]
  linarith

end DifferentialGeometry
