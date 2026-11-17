module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Real

theorem pi_div_two_le_arccos_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    Real.pi / 2 ≤ Real.arccos z := by
  refine le_of_not_gt fun hlt => ?_
  have hpos := Real.arccos_lt_pi_div_two.mp hlt
  linarith

end Real
