module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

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

end DifferentialGeometry.Analysis
