module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem vol_le_of_normalized {V₁ V₀ a t T c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hat : a ≤ t)
    (htT : t ≤ T) (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁)
    (h : V₁ / (t + c) ^ (3 / 2 : ℝ) ≤ V₀ / (a + c) ^ (3 / 2 : ℝ)) :
    V₁ ≤ V₀ * ((T + c) ^ (3 / 2 : ℝ) / c ^ (3 / 2 : ℝ)) := by
  have htp : 0 < (t + c) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hap : 0 < (a + c) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hcp : 0 < c ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hc _
  rw [div_le_div_iff₀ htp hap] at h
  have h1 : c ^ (3 / 2 : ℝ) ≤ (a + c) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hc.le (by linarith) (by norm_num)
  have h2 : (t + c) ^ (3 / 2 : ℝ) ≤ (T + c) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  rw [mul_div_assoc', le_div_iff₀ hcp]
  have : V₁ * (a + c) ^ (3 / 2 : ℝ) ≤ V₀ * (t + c) ^ (3 / 2 : ℝ) := h
  have hV1 : V₁ * c ^ (3 / 2 : ℝ) ≤ V₁ * (a + c) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left h1 hV₁
  have hV2 : V₀ * (t + c) ^ (3 / 2 : ℝ) ≤ V₀ * (T + c) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left h2 hV₀
  linarith

end DifferentialGeometry.Analysis
