module

public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Complex

def cay (Z : ℂ) : ℂ := (I * Z + 1) / (Z + I)

def mobUnit (V : ℂ) : ℂ := (conj V - I) / (-(V + I))

theorem add_I_ne_zero {Z : ℂ} (hZ : 0 < Z.im) : Z + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [add_im, I_im, zero_im] at this
  linarith

theorem conj_sub_I_ne_zero {Z : ℂ} (hZ : 0 < Z.im) : conj Z - I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, conj_im, I_im, zero_im] at this
  linarith

theorem conj_cay (V : ℂ) : conj (cay V) = (1 - I * conj V) / (conj V - I) := by
  unfold cay
  rw [map_div₀]
  congr 1
  · simp only [map_add, map_mul, conj_I, map_one]
    ring
  · simp only [map_add, conj_I]
    ring

theorem cay_sub_cay {V W : ℂ} (hV : V + I ≠ 0) (hW : W + I ≠ 0) :
    cay W - cay V = -2 * (W - V) / ((W + I) * (V + I)) := by
  unfold cay
  rw [div_sub_div _ _ hW hV]
  congr 1
  linear_combination (W - V) * I_sq

theorem one_sub_conj_cay_mul {V W : ℂ} (hV : conj V - I ≠ 0) (hW : W + I ≠ 0) :
    1 - conj (cay V) * cay W = -2 * I * (W - conj V) / ((conj V - I) * (W + I)) := by
  rw [conj_cay]
  unfold cay
  rw [div_mul_div_comm, one_sub_div (mul_ne_zero hV hW)]
  congr 1
  linear_combination (conj V * W - 1) * I_sq

theorem mob_cay_cay {V W : ℂ} (hV : V + I ≠ 0) (hV' : conj V - I ≠ 0) (hW : W + I ≠ 0)
    (hWV : W - conj V ≠ 0) :
    diskMoebius (cay V) (cay W) = (W - V) * (conj V - I) / (I * (W - conj V) * (V + I)) := by
  unfold diskMoebius
  rw [cay_sub_cay hV hW, one_sub_conj_cay_mul hV' hW, div_div_div_eq,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hW hV)
      (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hWV))
      (mul_ne_zero (mul_ne_zero I_ne_zero hWV) hV)]
  ring

theorem mob_cay_affine {a : ℝ} (b : ℝ) (ha : 0 < a) {Z : ℂ} (hZ : 0 < Z.im) :
    diskMoebius (cay (b + a * I)) (cay (a * Z + b)) = mobUnit (b + a * I) * cay Z := by
  set V : ℂ := b + a * I with hVdef
  have hVim : 0 < V.im := by simp [hVdef, ha]
  have hV := add_I_ne_zero hVim
  have hV' := conj_sub_I_ne_zero hVim
  have hWim : 0 < ((a : ℂ) * Z + b).im := by
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    positivity
  have hW := add_I_ne_zero hWim
  have hZI := add_I_ne_zero hZ
  have hcV : conj V = b - a * I := by simp [hVdef]; ring
  have hWV : (a : ℂ) * Z + b - conj V = a * (Z + I) := by rw [hcV]; ring
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hWV0 : (a : ℂ) * Z + b - conj V ≠ 0 := by rw [hWV]; exact mul_ne_zero ha' hZI
  rw [mob_cay_cay hV hV' hW hWV0, hWV]
  have hWV2 : (a : ℂ) * Z + b - V = a * (Z - I) := by rw [hVdef]; ring
  rw [hWV2]
  unfold mobUnit cay
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero I_ne_zero
    (mul_ne_zero ha' hZI)) hV) (mul_ne_zero (neg_ne_zero.mpr hV) hZI)]
  linear_combination (-(a * (conj V - I) * (V + I) * (Z + I) * Z)) * I_sq

theorem norm_mobUnit {V : ℂ} (hV : V + I ≠ 0) : ‖mobUnit V‖ = 1 := by
  unfold mobUnit
  have h : conj V - I = conj (V + I) := by simp only [map_add, conj_I]; ring
  rw [norm_div, norm_neg, h, norm_conj, div_self (norm_ne_zero_iff.mpr hV)]

end Complex
