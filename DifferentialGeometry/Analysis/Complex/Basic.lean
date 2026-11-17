module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem norm_cosh_sq (s θ : ℝ) :
    ‖Complex.cosh ((s : ℂ) + (θ : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh s ^ 2 + Real.cos θ ^ 2 := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_add_mul_I]
  nlinarith [Real.cosh_sq s, Real.sin_sq_add_cos_sq θ]

end DifferentialGeometry.Analysis
