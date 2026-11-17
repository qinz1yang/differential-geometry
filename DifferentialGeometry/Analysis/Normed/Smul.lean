module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem norm_smul_le_of_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) {x : E} (hx : ‖x‖ ≤ 1) : ‖c • x‖ ≤ c := by
  rw [norm_smul, Real.norm_of_nonneg hc]
  nlinarith

theorem norm_smul_inv_le_one_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) {y : E} (hy : ‖y‖ ≤ c) : ‖c⁻¹ • y‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  have h := mul_le_mul_of_nonneg_left hy (le_of_lt (inv_pos.mpr hc))
  rwa [inv_mul_cancel₀ (ne_of_gt hc)] at h

theorem norm_neg_div_norm_sq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) : ‖-(4 / ‖w‖ ^ 2) • w‖ = 4 / ‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem neg_div_norm_sq_smul_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) : -(4 / ‖w‖ ^ 2) • w ≠ 0 := by
  refine smul_ne_zero (neg_ne_zero.2 (ne_of_gt (by positivity))) hw

theorem neg_div_norm_sq_smul_involutive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : E} (hw : w ≠ 0) :
    -(4 / ‖-(4 / ‖w‖ ^ 2) • w‖ ^ 2) • (-(4 / ‖w‖ ^ 2) • w) = w := by
  rw [norm_neg_div_norm_sq_smul hw, smul_smul]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  convert one_smul ℝ w using 2
  field_simp

end DifferentialGeometry.Analysis
