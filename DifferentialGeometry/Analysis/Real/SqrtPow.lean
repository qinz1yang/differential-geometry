module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace DifferentialGeometry.Analysis.Real

theorem sqrt_pow_eq_pow_sqrt (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    Real.sqrt (c ^ n) = Real.sqrt c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hc n), ih, pow_succ]

end DifferentialGeometry.Analysis.Real
