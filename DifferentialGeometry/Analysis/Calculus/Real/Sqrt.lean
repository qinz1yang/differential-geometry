module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem le_div_sqrt_two_of_sq_le {k r : ℝ} (hr : 0 < r)
    (h : k ^ 2 ≤ r ^ 2 / 2) : k ≤ r / Real.sqrt 2 := by
  by_cases hk : 0 ≤ k
  · have hsqrt : 0 < Real.sqrt 2 := by positivity
    have hb2 : (r / Real.sqrt 2) ^ 2 = r ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    exact (sq_le_sq₀ hk (div_pos hr hsqrt).le).mp (by rwa [hb2])
  · have hnonneg : 0 ≤ r / Real.sqrt 2 :=
      div_nonneg hr.le (Real.sqrt_nonneg 2)
    linarith

theorem ofReal_sqrt_le_two_mul (a b : ℝ) (h : a ≤ 2 * b) :
    ENNReal.ofReal (Real.sqrt a) ≤ ((2 : NNReal) : ENNReal) * ENNReal.ofReal (Real.sqrt b) := by
  have h1 : Real.sqrt a ≤ 2 * Real.sqrt b := by
    calc Real.sqrt a ≤ Real.sqrt (2 * b) := Real.sqrt_le_sqrt h
      _ = Real.sqrt 2 * Real.sqrt b := Real.sqrt_mul (by norm_num) b
      _ ≤ 2 * Real.sqrt b := by
        gcongr
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
  calc ENNReal.ofReal (Real.sqrt a) ≤ ENNReal.ofReal (2 * Real.sqrt b) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ((2 : NNReal) : ENNReal) * ENNReal.ofReal (Real.sqrt b) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp

namespace Analysis

theorem rpow_three_halves_eq {x : ℝ} (hx : 0 < x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

end Analysis

end DifferentialGeometry
