module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Mul

public section

set_option autoImplicit false

section

namespace DifferentialGeometry.Analysis

theorem odeBarrier_hasDerivAt {q s : ℝ} (hs : q * s < 1) :
    HasDerivAt (fun r : ℝ => q / (1 - q * r)) ((q / (1 - q * s)) ^ 2) s := by
  have hden : (1 - q * s) ≠ 0 := by linarith
  have hd : HasDerivAt (fun r : ℝ => 1 - q * r) (-q) s := by
    simpa using ((hasDerivAt_id s).const_mul q).const_sub 1
  have h := (hasDerivAt_const s q).div hd hden
  convert h using 1
  field_simp
  ring

end DifferentialGeometry.Analysis
