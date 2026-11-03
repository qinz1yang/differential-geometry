module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem norm_le_mul_sqrt_of_unit {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : V → F) (q : V → ℝ)
    (hD : ∀ (c : ℝ) (w : V), D (c • w) = c • D w)
    (hq : ∀ (c : ℝ) (w : V), q (c • w) = c ^ 2 * q w) (hq0 : ∀ w, 0 ≤ q w)
    (hqz : ∀ w, q w = 0 → D w = 0) {e : ℝ}
    (he : ∀ w, q w = 1 → ‖D w‖ < e) (w : V) :
    ‖D w‖ ≤ e * Real.sqrt (q w) := by
  by_cases hw : q w = 0
  · rw [hqz w hw, norm_zero, hw, Real.sqrt_zero, mul_zero]
  · have hpos : 0 < q w := lt_of_le_of_ne (hq0 w) (Ne.symm hw)
    have hr : 0 < Real.sqrt (q w) := Real.sqrt_pos.mpr hpos
    have hr2 : Real.sqrt (q w) ^ 2 = q w := Real.sq_sqrt hpos.le
    have hw1 : q ((Real.sqrt (q w))⁻¹ • w) = 1 := by
      rw [hq, inv_pow, hr2, inv_mul_cancel₀ hpos.ne']
    have h1 := he _ hw1
    have h2 : D w = Real.sqrt (q w) • D ((Real.sqrt (q w))⁻¹ • w) := by
      rw [← hD, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
    exact mul_le_mul_of_nonneg_right h1.le hr.le

end DifferentialGeometry.Analysis
