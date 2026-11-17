module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Real

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Complex

theorem abs_sub_sub_norm_le_norm_sub (z : ℂ) (c c' : ℝ) :
    |c - c'| - ‖z - c‖ ≤ ‖z - c'‖ := by
  have h := norm_sub_le (z - c') (z - c)
  rw [show z - (c' : ℂ) - (z - c) = ((c - c' : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at h
  linarith

end DifferentialGeometry.Analysis.Complex
