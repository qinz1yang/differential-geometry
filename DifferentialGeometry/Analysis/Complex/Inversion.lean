module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Complex

theorem normSq_add_inv_mul (c : ℝ) {w : ℂ} (hw : w ≠ 0) :
    normSq ((c : ℂ) + w⁻¹) * normSq w =
      c ^ 2 * normSq w + 2 * c * w.re + 1 := by
  have h1 : (c : ℂ) + w⁻¹ = ((c : ℂ) * w + 1) / w := by field_simp
  rw [h1, normSq_div, div_mul_cancel₀ _ (normSq_pos.mpr hw).ne']
  rw [normSq_apply, normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re,
    add_im, mul_im, add_zero, one_im]
  ring

end Complex

namespace DifferentialGeometry.Analysis

open Complex

theorem norm_add_inv_le_iff (c k : ℝ) (hk : 0 ≤ k) {w : ℂ} (hw : w ≠ 0) :
    ‖(c : ℂ) + w⁻¹‖ ≤ k ↔
      c ^ 2 * Complex.normSq w + 2 * c * w.re + 1 ≤ k ^ 2 * Complex.normSq w := by
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  constructor
  · intro h
    have hsq : Complex.normSq ((c : ℂ) + w⁻¹) ≤ k ^ 2 := by
      rw [← Complex.sq_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hmul := mul_le_mul_of_nonneg_right hsq hn.le
    rwa [Complex.normSq_add_inv_mul c hw] at hmul
  · intro h
    have hmul : Complex.normSq ((c : ℂ) + w⁻¹) * Complex.normSq w ≤
        k ^ 2 * Complex.normSq w := by
      rw [Complex.normSq_add_inv_mul c hw]
      exact h
    have hsq : Complex.normSq ((c : ℂ) + w⁻¹) ≤ k ^ 2 :=
      le_of_mul_le_mul_right hmul hn
    rw [← Complex.sq_norm] at hsq
    exact le_of_sq_le_sq hsq hk

theorem norm_add_inv_lt_iff (c k : ℝ) (hk : 0 ≤ k) {w : ℂ} (hw : w ≠ 0) :
    ‖(c : ℂ) + w⁻¹‖ < k ↔
      c ^ 2 * Complex.normSq w + 2 * c * w.re + 1 < k ^ 2 * Complex.normSq w := by
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  constructor
  · intro h
    have hsq : Complex.normSq ((c : ℂ) + w⁻¹) < k ^ 2 := by
      rw [← Complex.sq_norm]
      exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    have hmul := mul_lt_mul_of_pos_right hsq hn
    rwa [Complex.normSq_add_inv_mul c hw] at hmul
  · intro h
    have hle : ‖(c : ℂ) + w⁻¹‖ ≤ k := (norm_add_inv_le_iff c k hk hw).mpr h.le
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hsq : Complex.normSq ((c : ℂ) + w⁻¹) = k ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, heq]
    have hmul : c ^ 2 * Complex.normSq w + 2 * c * w.re + 1 =
        k ^ 2 * Complex.normSq w := by
      rw [← Complex.normSq_add_inv_mul c hw, hsq]
    linarith

theorem le_norm_add_inv_iff (c k : ℝ) (hk : 0 ≤ k) {w : ℂ} (hw : w ≠ 0) :
    k ≤ ‖(c : ℂ) + w⁻¹‖ ↔
      k ^ 2 * Complex.normSq w ≤ c ^ 2 * Complex.normSq w + 2 * c * w.re + 1 := by
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  constructor
  · intro h
    have hsq : k ^ 2 ≤ Complex.normSq ((c : ℂ) + w⁻¹) := by
      rw [← Complex.sq_norm]
      exact pow_le_pow_left₀ hk h 2
    have hmul := mul_le_mul_of_nonneg_right hsq hn.le
    rwa [Complex.normSq_add_inv_mul c hw] at hmul
  · intro h
    by_contra hlt
    push Not at hlt
    have := (norm_add_inv_lt_iff c k hk hw).mp hlt
    linarith

theorem lt_norm_add_inv_iff (c k : ℝ) (hk : 0 ≤ k) {w : ℂ} (hw : w ≠ 0) :
    k < ‖(c : ℂ) + w⁻¹‖ ↔
      k ^ 2 * Complex.normSq w < c ^ 2 * Complex.normSq w + 2 * c * w.re + 1 := by
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  constructor
  · intro h
    have hsq : k ^ 2 < Complex.normSq ((c : ℂ) + w⁻¹) := by
      rw [← Complex.sq_norm]
      exact pow_lt_pow_left₀ h hk two_ne_zero
    have hmul := mul_lt_mul_of_pos_right hsq hn
    rwa [Complex.normSq_add_inv_mul c hw] at hmul
  · intro h
    have hle : k ≤ ‖(c : ℂ) + w⁻¹‖ := (le_norm_add_inv_iff c k hk hw).mpr h.le
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hsq : Complex.normSq ((c : ℂ) + w⁻¹) = k ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← heq]
    have hmul : c ^ 2 * Complex.normSq w + 2 * c * w.re + 1 =
        k ^ 2 * Complex.normSq w := by
      rw [← Complex.normSq_add_inv_mul c hw, hsq]
    linarith

end DifferentialGeometry.Analysis

namespace Complex

theorem inv_re_im_bound {u : ℂ} (hu : u ≠ 0) {C R : ℝ} (hR : 0 ≤ R)
    (h : 1 - 2 * C * u.re ≤ (R ^ 2 - C ^ 2) * Complex.normSq u) :
    |(u⁻¹).re - C| ≤ R ∧ |(u⁻¹).im| ≤ R := by
  have hnorm : ‖(-(C : ℂ)) + u⁻¹‖ ≤ R := by
    simpa only [Complex.ofReal_neg] using
      (DifferentialGeometry.Analysis.norm_add_inv_le_iff (-C) R hR hu).mpr (by nlinarith)
  constructor
  · have hre := (Complex.abs_re_le_norm ((-(C : ℂ)) + u⁻¹)).trans hnorm
    convert hre using 2
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    ring
  · have him := (Complex.abs_im_le_norm ((-(C : ℂ)) + u⁻¹)).trans hnorm
    simpa only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add] using him

end Complex

end
