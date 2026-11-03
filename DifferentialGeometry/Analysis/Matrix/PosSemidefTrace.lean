module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Matrix

theorem trace_mul_nonneg_of_posSemidef {a b c A B C : ℝ}
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgram : 0 ≤ A * B - C ^ 2)
    (hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * c + t ^ 2 * b) :
    0 ≤ a * B + b * A - 2 * c * C := by
  by_cases hB0 : B = 0
  · rw [hB0, mul_zero] at hgram
    have hC0 : C = 0 := by nlinarith only [hgram]
    simpa only [hB0, hC0, mul_zero, zero_add, sub_zero] using mul_nonneg hb hA
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have h := mul_nonneg (hquad (-(C / B))) (sq_nonneg B)
    have heq : (a + 2 * (-(C / B)) * c + (-(C / B)) ^ 2 * b) * B ^ 2
        = a * B ^ 2 - 2 * c * C * B + b * C ^ 2 := by
      field_simp [hB0]
      ring
    rw [heq] at h
    have hsum := add_nonneg h (mul_nonneg hb hgram)
    have hid : (a * B ^ 2 - 2 * c * C * B + b * C ^ 2) + b * (A * B - C ^ 2)
        = B * (a * B + b * A - 2 * c * C) := by ring
    rw [hid] at hsum
    exact nonneg_of_mul_nonneg_right hsum hBpos

end DifferentialGeometry.Analysis.Matrix
