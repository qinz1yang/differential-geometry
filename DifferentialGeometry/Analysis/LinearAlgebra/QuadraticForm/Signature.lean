module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.QuadraticForm

theorem neg_one_pow_sigNeg_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (Q : QuadraticForm ℝ E)
    (hQ : (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft) :
    (-1 : ℤ)^sigNeg (-Q) = (-1 : ℤ)^Module.finrank ℝ E * (-1 : ℤ)^sigNeg Q := by
  have hr : Q.radical = ⊥ := by
    rw [QuadraticMap.radical_eq_ker_associated, LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ]
  have hs := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hr, finrank_bot, add_zero] at hs
  rw [sigNeg_neg, ← hs, pow_add, mul_assoc, ← mul_pow]
  norm_num

end DifferentialGeometry.QuadraticForm
