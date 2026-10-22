import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.LongTime

theorem four_pi_div_sqrt_three_lt_eight_NK : 4 * Real.pi / Real.sqrt 3 < 8 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h3 : (1.73 : ℝ) < Real.sqrt 3 := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem stabilityRadiusConstant_half_lt_eight_NK :
    2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))) < 8 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hs : Real.sqrt (2 / (3 * (1 / 2))) < 1.16 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : 2 * Real.pi * 1.16 < 8 := by linarith
  have h2 : 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))) < 2 * Real.pi * 1.16 :=
    mul_lt_mul_of_pos_left hs (by linarith [Real.pi_pos])
  exact lt_trans h2 h1

theorem stabilityRadiusConstant_half_eq_NK :
    2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2))) = 4 * Real.pi / Real.sqrt 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h : Real.sqrt (2 / (3 * (1 / 2))) = 2 / Real.sqrt 3 := by
    rw [show (2 : ℝ) / (3 * (1 / 2)) = 2 ^ 2 / 3 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h]
  ring

theorem radius_eight_not_le_stabilityRadius_NK
    (h : (8 : ℝ) ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2)))) : False :=
  absurd stabilityRadiusConstant_half_lt_eight_NK (not_lt.mpr h)

end DifferentialGeometry.RicciFlow.LongTime
