module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Complex

namespace DifferentialGeometry.Geometry.Euclidean

def twoCircle (a b A B w P : ℝ) : ℂ :=
  ((a + (A ^ 2 - B ^ 2 + (b - a) ^ 2) / (2 * (b - a)) : ℝ) : ℂ) +
    ((w * Real.sqrt P / (2 * |b - a|) : ℝ) : ℂ) * I

@[simp] theorem twoCircle_re (a b A B w P : ℝ) :
    (twoCircle a b A B w P).re = a + (A ^ 2 - B ^ 2 + (b - a) ^ 2) / (2 * (b - a)) := by
  simp only [twoCircle, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
  ring

@[simp] theorem twoCircle_im (a b A B w P : ℝ) :
    (twoCircle a b A B w P).im = w * Real.sqrt P / (2 * |b - a|) := by
  simp only [twoCircle, add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]
  ring

theorem twoCircle_mem_circles {a b A B w P : ℝ} (hab : a ≠ b) (hP : 0 ≤ P)
    (hH : ((A + B) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A - B) ^ 2) = w ^ 2 * P) :
    Complex.normSq (twoCircle a b A B w P - a) = A ^ 2 ∧
      Complex.normSq (twoCircle a b A B w P - b) = B ^ 2 ∧
      (0 ≤ w → 0 ≤ (twoCircle a b A B w P).im) ∧
      (w ≤ 0 → (twoCircle a b A B w P).im ≤ 0) := by
  have hleft : Complex.normSq (twoCircle a b A B w P - a) = A ^ 2 := by
    have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hd2 : |b - a| ^ 2 = (b - a) ^ 2 := sq_abs _
    rw [Complex.normSq_apply]
    simp only [sub_re, sub_im, twoCircle_re, twoCircle_im, ofReal_re, ofReal_im, sub_zero,
      add_sub_cancel_left]
    have habs : |b - a| ≠ 0 := abs_ne_zero.2 hd
    have e : w * Real.sqrt P / (2 * |b - a|) * (w * Real.sqrt P / (2 * |b - a|)) =
        w ^ 2 * P / (4 * (b - a) ^ 2) := by
      rw [div_mul_div_comm, ← hd2]
      congr 1
      · rw [mul_mul_mul_comm, Real.mul_self_sqrt hP]
        ring
      · ring
    rw [e, ← hH]
    field_simp
    ring
  have hright : Complex.normSq (twoCircle a b A B w P - b) = B ^ 2 := by
    have h := hleft
    have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    rw [Complex.normSq_apply] at h ⊢
    simp only [sub_re, sub_im, twoCircle_re, twoCircle_im, ofReal_re, ofReal_im, sub_zero,
      add_sub_cancel_left] at h ⊢
    set m := (A ^ 2 - B ^ 2 + (b - a) ^ 2) / (2 * (b - a)) with hm
    have hm' : m * (2 * (b - a)) = A ^ 2 - B ^ 2 + (b - a) ^ 2 := by
      rw [hm]
      field_simp
    have e : a + m - b = m - (b - a) := by ring
    rw [e]
    nlinarith [hm', h]
  refine ⟨hleft, hright, ?_, ?_⟩
  · intro hw
    rw [twoCircle_im]
    have hd : 0 < 2 * |b - a| := by
      have : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 hab.symm)
      positivity
    exact div_nonneg (mul_nonneg hw (Real.sqrt_nonneg P)) hd.le
  · intro hw
    rw [twoCircle_im]
    have hd : 0 < 2 * |b - a| := by
      have : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 hab.symm)
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hw (Real.sqrt_nonneg P)) hd.le

end DifferentialGeometry.Geometry.Euclidean

end
