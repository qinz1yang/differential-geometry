module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex

namespace DifferentialGeometry.Geometry.Euclidean

theorem normSq_polar_sub (R c θ : ℝ) :
    ‖(R : ℂ) * exp ((θ : ℂ) * I) - c‖ ^ 2 = R ^ 2 - 2 * c * R * Real.cos θ + c ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, ofReal_re, ofReal_im, sub_zero]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination R ^ 2 * this

end DifferentialGeometry.Geometry.Euclidean
