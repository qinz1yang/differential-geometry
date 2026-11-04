module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem circle_mul_add_ne_zero {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) (t : Circle) :
    a * (t : ℂ) + b ≠ 0 := by
  intro hzero
  have hb : b = -(a * (t : ℂ)) := by
    linear_combination hzero
  have hnorm : ‖b‖ = ‖a‖ := by
    rw [hb, norm_neg, norm_mul, Circle.norm_coe, mul_one]
  exact h hnorm.symm

end DifferentialGeometry.Analysis
