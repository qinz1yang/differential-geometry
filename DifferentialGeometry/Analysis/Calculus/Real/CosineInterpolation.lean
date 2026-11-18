module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_radialParam (A R t : ℝ) :
    HasDerivAt (fun t : ℝ => A + (1 - Real.cos (Real.pi * t)) / 2 * (R - A))
      (Real.pi * Real.sin (Real.pi * t) / 2 * (R - A)) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * t) * (Real.pi * 1)) t :=
    (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
  have h2 := (((h1.const_sub 1).div_const 2).mul_const (R - A)).const_add A
  convert h2 using 1
  ring

end DifferentialGeometry.Analysis
