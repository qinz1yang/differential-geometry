module

public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Real.Angle

theorem eq_of_coe_angle_eq_of_abs_sub_lt_two_pi {x y : ℝ}
    (h : (x : Real.Angle) = y) (hxy : |x - y| < 2 * Real.pi) : x = y := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  rw [hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hxy
  have hk1 : |(k : ℝ)| < 1 := by
    nlinarith only [hxy, Real.pi_pos]
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk1)
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith only [hk]

end Real.Angle

end
