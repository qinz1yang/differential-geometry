module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem sqrt_inv_sub_mul_lt_add_of_le {d η ε : ℝ} (hd : 0 ≤ d) (hη : 0 < η)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hε : ε ≤ η / (2 * (d + 1))) :
    Real.sqrt ((1 - ε)⁻¹) * d < d + η := by
  have hL : Real.sqrt ((1 - ε)⁻¹) ≤ 1 + ε := by
    rw [Real.sqrt_le_left (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    have h1 : 0 ≤ 1 - ε - ε ^ 2 := by nlinarith
    nlinarith [mul_nonneg hε0.le h1]
  have hεd : ε * d < η := by
    have h1 : ε * d ≤ η / (2 * (d + 1)) * d := mul_le_mul_of_nonneg_right hε hd
    have h2 : η / (2 * (d + 1)) * d < η := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  calc Real.sqrt ((1 - ε)⁻¹) * d ≤ (1 + ε) * d := mul_le_mul_of_nonneg_right hL hd
    _ < d + η := by nlinarith

end DifferentialGeometry.Analysis
