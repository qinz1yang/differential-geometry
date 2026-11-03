module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem sq_le_of_mul_le_of_le_mul_sqrt {a S V W : ℝ} (hV : 0 < V) (ha : 0 < a)
    (ha1 : a ≤ 1) (h1 : V * a ≤ W) (h2 : W ≤ V * (S * Real.sqrt S)) : a ^ 2 ≤ S := by
  by_contra h
  have hlt : S < a ^ 2 := lt_of_not_ge h
  have hva : a ≤ S * Real.sqrt S := le_of_mul_le_mul_left (h1.trans h2) hV
  rcases le_total 0 S with hS | hSneg
  · have hx2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
    have hxnonneg : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
    have hxlt : Real.sqrt S < a := by
      nlinarith [sq_nonneg (a - Real.sqrt S)]
    have hSpos : 0 < S := by
      rcases eq_or_lt_of_le hS with h0 | h0
      · rw [← h0] at hva
        simp only [Real.sqrt_zero, mul_zero] at hva
        linarith
      · exact h0
    have hx1 : Real.sqrt S < 1 := lt_of_lt_of_le hxlt ha1
    have hx3lt : Real.sqrt S ^ 3 < Real.sqrt S := by
      have hx2lt : Real.sqrt S ^ 2 < 1 := by nlinarith
      calc Real.sqrt S ^ 3 = Real.sqrt S * Real.sqrt S ^ 2 := by ring
        _ < Real.sqrt S * 1 := by
            exact mul_lt_mul_of_pos_left hx2lt (Real.sqrt_pos.mpr hSpos)
        _ = Real.sqrt S := mul_one _
    have hSsqrt : S * Real.sqrt S = Real.sqrt S ^ 3 := by
      nth_rewrite 1 [← hx2]
      ring
    linarith
  · have hx0 : Real.sqrt S = 0 := Real.sqrt_eq_zero_of_nonpos hSneg
    rw [hx0, mul_zero, mul_zero] at h2
    have hpos : 0 < V * a := mul_pos hV ha
    linarith

end DifferentialGeometry
