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


theorem norm_sub_ofReal_bounds (z : ℂ) (c : ℝ) : ‖z‖ - |c| ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ‖z‖ + |c| := by
  have h1 := norm_sub_norm_le z (c : ℂ)
  have h2 := norm_sub_le z (c : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
  exact ⟨h1, h2⟩

end DifferentialGeometry.Analysis.Complex
