module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem sqrt_le_div_sqrt_pow_of_sqrt_mul_le (m : ℕ) {a N C : ℝ} (ha : 0 < a)
    (h : Real.sqrt (a ^ m * N) ≤ C) : Real.sqrt N ≤ C / (Real.sqrt a) ^ m := by
  have hsqrtpow (k : ℕ) : Real.sqrt (a ^ k) = (Real.sqrt a) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha.le k), ih]
  have hpow : (0 : ℝ) < (Real.sqrt a) ^ m := pow_pos (Real.sqrt_pos.mpr ha) m
  rw [Real.sqrt_mul (pow_nonneg ha.le m), hsqrtpow m] at h
  rw [le_div_iff₀ hpow, mul_comm]
  exact h

end DifferentialGeometry.Analysis
