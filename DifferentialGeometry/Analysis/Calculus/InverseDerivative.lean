module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

set_option autoImplicit false
noncomputable section

theorem HasDerivWithinAt.ringInverse {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (A : ℝ → Rˣ) (A' : R) (J : Set ℝ) (t : ℝ)
    (hA : HasDerivWithinAt (fun s => (A s : R)) A' J t) :
    HasDerivWithinAt (fun s => Ring.inverse (A s : R))
      (-(Ring.inverse (A t : R) * A' * Ring.inverse (A t : R))) J t := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) (A t)).comp_hasDerivWithinAt t hA
  convert h using 1
  · ext s
    simp only [Function.comp_apply, Ring.inverse_unit]
  · simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      Ring.inverse_unit]
