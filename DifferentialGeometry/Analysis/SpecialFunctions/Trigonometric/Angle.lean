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

namespace Real

theorem sin_two_mul_pi_mul_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    0 ≤ Real.sin (2 * Real.pi * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem sin_two_mul_pi_mul_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) :
    0 < Real.sin (2 * Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem sin_two_mul_pi_mul_nonpos {t : ℝ} (h0 : t ≤ 0) (h1 : -(1 / 2) ≤ t) :
    Real.sin (2 * Real.pi * t) ≤ 0 :=
  Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

theorem sin_two_mul_pi_mul_neg {t : ℝ} (h0 : t < 0) (h1 : -(1 / 2) < t) :
    Real.sin (2 * Real.pi * t) < 0 := by
  have h := sin_two_mul_pi_mul_pos (t := -t) (by linarith) (by linarith)
  rw [mul_neg, Real.sin_neg] at h
  linarith

theorem abs_sub_lt_pi_div_two_of_cos_pos {φ θ : ℝ} (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 2) (hc : 0 < Real.cos (θ - φ)) :
    |θ - φ| < Real.pi / 2 := by
  rw [abs_lt]
  constructor
  · by_contra hle
    push Not at hle
    have : Real.cos (θ - φ) ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hφ.2])
    linarith
  · by_contra hle
    push Not at hle
    have : Real.cos (θ - φ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hφ.1])
    linarith

end Real

end
