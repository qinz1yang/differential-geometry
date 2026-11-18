module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Real

theorem Int.eq_zero_of_abs_cast_lt_one {n : ℤ} (h : |(n : ℝ)| < 1) : n = 0 := by
  rw [abs_lt] at h
  have h1 : (-1 : ℤ) < n := (Int.cast_lt (R := ℝ)).mp (by simpa using h.1)
  have h2 : n < 1 := (Int.cast_lt (R := ℝ)).mp (by simpa using h.2)
  omega

end DifferentialGeometry.Analysis.Real
