module

public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.Arctan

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

theorem arctan_mem_Ioc_pi_div_four {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    0 < Real.arctan t ∧ Real.arctan t ≤ Real.pi / 4 := by
  refine ⟨Real.arctan_pos.2 h0, ?_⟩
  rcases lt_or_eq_of_le h1 with ht | rfl
  · have h := Real.arctan_lt_add_of_lt_tan_add (x := 1) (y := 0) (z := t)
      zero_lt_one le_rfl zero_le_one h1 (by intro _; simpa using ht)
    simpa using h.le
  · rw [Real.arctan_one]

theorem tan_add_tan_of_add_eq_arctan {x y t : ℝ} (hx0 : 0 < x) (hx : x < Real.pi / 4) (hy0 : 0 < y)
    (hy : y < Real.pi / 4) (hxy : x + y = Real.arctan t) :
    Real.tan x + Real.tan y = t * (1 - Real.tan x * Real.tan y) := by
  have hpi := Real.pi_pos
  have htx : Real.tan x < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hx
  have hty : Real.tan y < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hy
  have hx' := Real.tan_pos_of_pos_of_lt_pi_div_two hx0 (by linarith)
  have hy' := Real.tan_pos_of_pos_of_lt_pi_div_two hy0 (by linarith)
  have hlt : Real.tan x * Real.tan y < 1 := by nlinarith
  have e : Real.arctan ((Real.tan x + Real.tan y) / (1 - Real.tan x * Real.tan y)) =
      Real.arctan t := by
    rw [← Real.arctan_add hlt, Real.arctan_tan (by linarith) (by linarith),
      Real.arctan_tan (by linarith) (by linarith), hxy]
  have e' := Real.arctan_injective e
  rw [div_eq_iff (by linarith)] at e'
  exact e'

theorem sin_nonneg_and_sin_sub_nonneg {θ φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ θ)
    (hθ : θ ≤ Real.pi / 2) :
    0 ≤ Real.sin φ ∧ 0 ≤ Real.sin (θ - φ) := by
  have hpi := Real.pi_pos
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith),
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩

end Real

end
