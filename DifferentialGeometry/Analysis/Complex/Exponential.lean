module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis.Complex

theorem exp_neg_mul_exp_two_mul_conj (x : ℝ) (w : ℂ) :
    exp (-((x : ℂ) * I)) * (exp (2 * (x : ℂ) * I) * conj w) =
      conj (exp (-((x : ℂ) * I)) * w) := by
  rw [map_mul, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

end DifferentialGeometry.Analysis.Complex
