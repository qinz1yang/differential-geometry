module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem eq_of_sum_sq_le_sum_sq_div_three {l1 l2 l3 : ℝ}
    (h : l1 ^ 2 + l2 ^ 2 + l3 ^ 2 ≤ (l1 + l2 + l3) ^ 2 / 3) :
    l1 = l2 ∧ l2 = l3 := by
  have hzero : (l1 - l2) ^ 2 + (l1 - l3) ^ 2 + (l2 - l3) ^ 2 = 0 := by
    have h' : 3 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) ≤ (l1 + l2 + l3) ^ 2 := by
      nlinarith
    nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l1 - l3), sq_nonneg (l2 - l3)]
  have h12 : (l1 - l2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (l1 - l3), sq_nonneg (l2 - l3)]
  have h23 : (l2 - l3) ^ 2 = 0 := by
    nlinarith [sq_nonneg (l1 - l2), sq_nonneg (l1 - l3)]
  constructor <;> nlinarith

end DifferentialGeometry
