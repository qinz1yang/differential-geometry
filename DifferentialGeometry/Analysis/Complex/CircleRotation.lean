module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Analysis.Complex.Circle

@[expose] public section

theorem rotation_exp_circleMap (α θ : ℝ) :
    rotation (Circle.exp α) (circleMap 0 1 θ) = circleMap 0 1 (α + θ) := by
  simp [rotation_apply, Circle.coe_exp, circleMap, Complex.exp_add, add_mul]

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem re_exp_neg_mul (θ : ℝ) (w : ℂ) :
    (exp (-((θ : ℂ) * I)) * w).re = Real.cos θ * w.re + Real.sin θ * w.im := by
  rw [show -((θ : ℂ) * I) = (((-θ : ℝ) : ℂ) * I) by push_cast; ring,
    mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]
  ring

theorem re_conj_mul_exp_rot (b ζ : ℂ) (t : ℝ) :
    (conj b * (ζ * exp ((t : ℂ) * I))).re =
      (conj b * ζ).re * Real.cos t - (conj b * ζ).im * Real.sin t := by
  rw [← mul_assoc, mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem exp_neg_two_pi_div_nat_pow {p : ℕ} (hp : 0 < p) :
    exp (((-2 * Real.pi / p : ℝ) : ℂ) * I) ^ p = 1 := by
  rw [← Complex.exp_nat_mul]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h : (p : ℂ) * (((-2 * Real.pi / p : ℝ) : ℂ) * I) =
      (-1 : ℤ) * (2 * Real.pi * I) := by
    push_cast
    field_simp [hp0]
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-1)

theorem re_mul_exp_mul_I (c : ℂ) (θ : ℝ) :
    (c * exp (θ * I)).re = c.re * Real.cos θ - c.im * Real.sin θ := by
  rw [Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

end DifferentialGeometry.Analysis

namespace Complex

theorem conj_exp_two_mul_ofReal_mul_I_mul_self (θ : ℝ) :
    conj (exp (2 * (θ : ℂ) * I)) * exp (2 * (θ : ℂ) * I) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [map_ofNat]

theorem conj_exp_neg_two_mul_ofReal_mul_I_mul_self (θ : ℝ) :
    conj (exp (-(2 * (θ : ℂ) * I))) * exp (-(2 * (θ : ℂ) * I)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [map_ofNat]

theorem exp_neg_ofReal_mul_I_eq_conj (θ : ℝ) :
    exp (((-θ : ℝ) : ℂ) * I) = conj (exp ((θ : ℂ) * I)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem exp_two_pi_sub_mul_I (θ : ℝ) :
    exp (((2 * Real.pi - θ : ℝ) : ℂ) * I) = conj (exp ((θ : ℂ) * I)) := by
  rw [← Complex.exp_conj]
  have : conj ((θ : ℂ) * I) = -((θ : ℂ) * I) := by simp
  rw [this, show (((2 * Real.pi - θ : ℝ) : ℂ) * I) = -((θ : ℂ) * I) + 2 * Real.pi * I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem norm_mul_exp_I (ζ : ℂ) (t : ℝ) : ‖ζ * exp ((t : ℂ) * I)‖ = ‖ζ‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_exp_two_mul_ofReal_mul_I (x : ℝ) : ‖exp (2 * (x : ℂ) * I)‖ = 1 := by
  rw [show 2 * (x : ℂ) * I = ((2 * x : ℝ) : ℂ) * I by push_cast; ring,
    _root_.Complex.norm_exp_ofReal_mul_I]

theorem norm_exp_neg_two_mul_ofReal_mul_I (θ : ℝ) : ‖exp (-(2 * (θ : ℂ) * I))‖ = 1 :=
  Complex.norm_eq_one_of_conj_mul_self (conj_exp_neg_two_mul_ofReal_mul_I_mul_self θ)

theorem norm_neg_exp_ofReal_mul_I (x : ℝ) : ‖-exp ((x : ℂ) * I)‖ = 1 := by
  rw [norm_neg, _root_.Complex.norm_exp_ofReal_mul_I]

theorem hasDerivAt_mul_exp_I (ζ : ℂ) :
    HasDerivAt (fun t : ℝ => ζ * exp ((t : ℂ) * I)) (ζ * I) 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp.const_mul ζ
  refine h.congr_deriv ?_
  simp

theorem hasDerivAt_im_mul_rot (c φ : ℂ) :
    HasDerivAt (fun t : ℝ => (c * (φ * exp ((t : ℂ) * I))).im) (c * φ).re 0 := by
  have he : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * I)) I 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by
      simpa using h1.mul_const I
    simpa using h2.cexp
  have h : HasDerivAt (fun t : ℝ => c * (φ * exp ((t : ℂ) * I))) (c * (φ * I)) 0 :=
    (he.const_mul φ).const_mul c
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
  refine him.congr_deriv ?_
  simp [mul_im, I_re, I_im, mul_re]
  ring

theorem conj_exp_ofReal_mul_I_mul_exp (θ : ℝ) :
    conj (exp ((θ : ℂ) * I)) * exp ((θ : ℂ) * I) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  exact Complex.exp_zero

theorem conj_neg_exp_ofReal_mul_I_mul_neg_exp (θ : ℝ) :
    conj (-exp ((θ : ℂ) * I)) * -exp ((θ : ℂ) * I) = 1 := by
  rw [map_neg, neg_mul_neg]
  exact conj_exp_ofReal_mul_I_mul_exp θ

theorem im_exp_neg_ofReal_mul_I_mul (θ : ℝ) (ρ : ℂ) :
    (exp (-((θ : ℂ) * I)) * ρ).im = -(exp ((θ : ℂ) * I) * conj ρ).im := by
  have h : exp ((θ : ℂ) * I) = conj (exp (-((θ : ℂ) * I))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [h, ← map_mul, Complex.conj_im, neg_neg]

theorem im_exp_mul_conj_ofReal_mul_exp (θ ρ φ : ℝ) :
    (exp ((θ : ℂ) * I) * conj ((ρ : ℂ) * exp ((φ : ℂ) * I))).im = ρ * Real.sin (θ - φ) := by
  have h (w : ℂ) : (exp ((θ : ℂ) * I) * conj w).im =
      Real.sin θ * w.re - Real.cos θ * w.im := by
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [h, re_ofReal_mul, im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.sin_sub]
  ring

theorem norm_neg_exp_neg_ofReal_mul_I (x : ℝ) : ‖-exp (-((x : ℂ) * I))‖ = 1 := by
  rw [norm_neg, show -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
    _root_.Complex.norm_exp_ofReal_mul_I]

theorem re_nonneg_of_im_exp_neg_mul_nonpos {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 2)
    {W : ℂ} (h1 : 0 ≤ W.im) (h2 : (exp (-((θ : ℂ) * I)) * W).im ≤ 0) : 0 ≤ W.re := by
  have him : (exp (-((θ : ℂ) * I)) * W).im =
      Real.cos θ * W.im - Real.sin θ * W.re := by
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg]
    ring
  rw [him] at h2
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ'⟩
  nlinarith [mul_nonneg hc h1]

theorem re_exp_neg_mul_nonneg {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 2) {w : ℂ}
    (h1 : 0 ≤ w.im) (h2 : (exp (-((θ : ℂ) * I)) * w).im ≤ 0) :
    0 ≤ (exp (-((θ : ℂ) * I)) * w).re := by
  have him : (exp (-((θ : ℂ) * I)) * w).im =
      Real.cos θ * w.im - Real.sin θ * w.re := by
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg]
    ring
  rw [him] at h2
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ'⟩
  have hx : 0 ≤ w.re := by nlinarith [mul_nonneg hc h1]
  rw [DifferentialGeometry.Analysis.re_exp_neg_mul]
  nlinarith [mul_nonneg hc hx, mul_nonneg hs.le h1]

theorem im_exp_ofReal_mul_I_mul_conj (θ : ℝ) (w : ℂ) :
    (exp ((θ : ℂ) * I) * conj w).im = Real.sin θ * w.re - Real.cos θ * w.im := by
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem re_nonneg_of_im_exp_mul_conj_nonneg {θ : ℝ} (h0 : 0 < θ) (hθ : θ ≤ Real.pi / 2)
    {w : ℂ} (h1 : 0 ≤ w.im) (h2 : 0 ≤ (exp ((θ : ℂ) * I) * conj w).im) : 0 ≤ w.re := by
  rw [im_exp_ofReal_mul_I_mul_conj] at h2
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ⟩
  have := mul_nonneg hc h1
  nlinarith

theorem exp_neg_ofReal_mul_I (θ : ℝ) : exp (-((θ : ℂ) * I)) = exp (((-θ : ℝ) : ℂ) * I) := by
  push_cast
  ring_nf

theorem conj_exp_neg_ofReal_mul_I (θ : ℝ) : conj (exp (-((θ : ℂ) * I))) = exp ((θ : ℂ) * I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem exp_neg_two_mul_ofReal_mul_I (θ : ℝ) :
    exp (-(2 * (θ : ℂ) * I)) = exp (-((θ : ℂ) * I)) * exp (-((θ : ℂ) * I)) := by
  rw [← Complex.exp_add]
  ring_nf

theorem exp_two_mul_ofReal_mul_I (θ : ℝ) :
    exp (2 * (θ : ℂ) * I) = exp ((θ : ℂ) * I) * exp ((θ : ℂ) * I) := by
  rw [← Complex.exp_add]
  ring_nf

end Complex
