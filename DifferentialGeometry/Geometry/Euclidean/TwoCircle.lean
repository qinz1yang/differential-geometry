module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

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

theorem heron_identity (A B d : ℝ) :
    4 * d ^ 2 * A ^ 2 - (A ^ 2 - B ^ 2 + d ^ 2) ^ 2 =
      ((A + B) ^ 2 - d ^ 2) * (d ^ 2 - (A - B) ^ 2) := by
  ring

section

variable {a b A B w P : ℝ}

theorem twoCircle_normSq_sub_right (hab : a ≠ b) (hP : 0 ≤ P)
    (hH : ((A + B) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A - B) ^ 2) = w ^ 2 * P) :
    normSq (twoCircle a b A B w P - b) = B ^ 2 :=
  (twoCircle_mem_circles hab hP hH).2.1

theorem norm_twoCircle_sub_left (hab : a ≠ b) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hH : ((A + B) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A - B) ^ 2) = w ^ 2 * P) :
    ‖twoCircle a b A B w P - a‖ = A := by
  conv_rhs => rw [← Real.sqrt_sq hA,
    ← (twoCircle_mem_circles hab hP hH).1,
    ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

theorem norm_twoCircle_sub_right (hab : a ≠ b) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hH : ((A + B) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A - B) ^ 2) = w ^ 2 * P) :
    ‖twoCircle a b A B w P - b‖ = B := by
  conv_rhs => rw [← Real.sqrt_sq hB, ← twoCircle_normSq_sub_right hab hP hH, ← Complex.sq_norm,
    Real.sqrt_sq (norm_nonneg _)]

theorem twoCircle_neg (a b A B w P : ℝ) :
    twoCircle a b A B (-w) P = conj (twoCircle a b A B w P) := by
  apply Complex.ext <;> simp [neg_div]

theorem twoCircle_congr_im {a b A B w P w' P' : ℝ}
    (h : w * Real.sqrt P = w' * Real.sqrt P') :
    twoCircle a b A B w P = twoCircle a b A B w' P' := by
  unfold twoCircle
  rw [h]

theorem twoCircle_neg_neg (a b A B w P : ℝ) :
    twoCircle (-a) (-b) A B w P = -conj (twoCircle a b A B w P) := by
  apply Complex.ext
  · simp only [twoCircle_re, neg_re, conj_re]
    by_cases hb : b - a = 0
    · have : -b - -a = 0 := by linarith
      rw [hb, this]
      simp
    · have : -b - -a ≠ 0 := by intro h; apply hb; linarith
      field_simp
      ring
  · simp only [twoCircle_im, neg_im, conj_im, neg_neg]
    rw [show -b - -a = -(b - a) by ring, abs_neg]

theorem twoCircle_im_pos (hab : a ≠ b) (hw : 0 < w) (hP : 0 < P) :
    0 < (twoCircle a b A B w P).im := by
  rw [twoCircle_im]
  have : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 hab.symm)
  have := Real.sqrt_pos.2 hP
  positivity

theorem twoCircle_im_eq_zero (a b A B P : ℝ) : (twoCircle a b A B 0 P).im = 0 := by
  simp

theorem twoCircle_im_neg (hab : a ≠ b) (hw : w < 0) (hP : 0 < P) :
    (twoCircle a b A B w P).im < 0 := by
  have h := twoCircle_im_pos (A := A) (B := B) hab (neg_pos.2 hw) hP
  rw [twoCircle_neg, conj_im] at h
  linarith

theorem contDiffAt_twoCircle {fA fB fw fP : ℂ → ℝ} {z : ℂ}
    (hA : ContDiffAt ℝ ∞ fA z) (hB : ContDiffAt ℝ ∞ fB z) (hw : ContDiffAt ℝ ∞ fw z)
    (hP : ContDiffAt ℝ ∞ fP z) (hP0 : 0 < fP z) (hab : a ≠ b) :
    ContDiffAt ℝ ∞ (fun u => twoCircle a b (fA u) (fB u) (fw u) (fP u)) z := by
  have hd : 2 * (b - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.2 hab.symm)
  have hre : ContDiffAt ℝ ∞
      (fun u => a + ((fA u) ^ 2 - (fB u) ^ 2 + (b - a) ^ 2) / (2 * (b - a))) z :=
    contDiffAt_const.add (((hA.pow 2).sub (hB.pow 2)).add contDiffAt_const |>.div_const _)
  have hs : ContDiffAt ℝ ∞ (fun u => Real.sqrt (fP u)) z := hP.sqrt hP0.ne'
  have him : ContDiffAt ℝ ∞ (fun u => fw u * Real.sqrt (fP u) / (2 * |b - a|)) z :=
    (hw.mul hs).div_const _
  have hc : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact ((hc.contDiffAt.comp z hre).add ((hc.contDiffAt.comp z him).mul contDiffAt_const))

theorem twoCircle_eq_left (hab : a ≠ b) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hH : ((A + B) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A - B) ^ 2) = w ^ 2 * P)
    {A' B' w' P' : ℝ} (hP' : 0 ≤ P') (hA' : 0 ≤ A')
    (hH' : ((A' + B') ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A' - B') ^ 2) = w' ^ 2 * P')
    (h : twoCircle a b A B w P = twoCircle a b A' B' w' P') : A = A' := by
  rw [← norm_twoCircle_sub_left hab hP hA hH, h, norm_twoCircle_sub_left hab hP' hA' hH']

theorem twoCircle_eq_right (hab : a ≠ b) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hH : ((A + B) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A - B) ^ 2) = w ^ 2 * P)
    {A' B' w' P' : ℝ} (hP' : 0 ≤ P') (hB' : 0 ≤ B')
    (hH' : ((A' + B') ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A' - B') ^ 2) = w' ^ 2 * P')
    (h : twoCircle a b A B w P = twoCircle a b A' B' w' P') : B = B' := by
  rw [← norm_twoCircle_sub_right hab hP hB hH, h, norm_twoCircle_sub_right hab hP' hB' hH']

end

theorem twoCircle_rescale (a b A B w P g : ℝ) (hg : 0 < g) :
    DifferentialGeometry.Geometry.Euclidean.twoCircle a b A B (w * g) P = DifferentialGeometry.Geometry.Euclidean.twoCircle a b A B w (P * g ^ 2) := by
  apply Complex.ext
  · simp only [DifferentialGeometry.Geometry.Euclidean.twoCircle_re]
  · simp only [DifferentialGeometry.Geometry.Euclidean.twoCircle_im]
    rcases le_or_gt 0 P with hP | hP
    · rw [Real.sqrt_mul hP, Real.sqrt_sq hg.le]
      ring
    · rw [Real.sqrt_eq_zero'.2 hP.le, Real.sqrt_eq_zero'.2 (by nlinarith)]
      ring

theorem twoCircle_swap (a b A B w P : ℝ) : twoCircle a b A B w P = twoCircle b a B A w P := by
  by_cases hab : a = b
  · subst hab
    apply Complex.ext <;> simp
  · have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hd' : a - b ≠ 0 := sub_ne_zero.2 hab
    apply Complex.ext
    · simp only [twoCircle_re]
      field_simp
      ring
    · simp only [twoCircle_im, abs_sub_comm]

end DifferentialGeometry.Geometry.Euclidean

end
