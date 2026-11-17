module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem earlier_smaller_normalized_radius {b r q t v : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (ht : 0 ≤ t) (hv : 0 ≤ v) (htv : t / 2 ≤ v)
    (hr : r ≤ b * Real.sqrt t) (hqr : q ≤ r / 2) :
    q ≤ b * Real.sqrt v := by
  have hr0 : 0 ≤ r := by linarith
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  rw [mul_pow, Real.sq_sqrt ht] at hr2
  have hq2 := pow_le_pow_left₀ hq hqr 2
  rw [div_pow] at hq2
  have hbt : b ^ 2 * t ≤ b ^ 2 * (2 * v) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b)
  have hsqrt : (b * Real.sqrt v) ^ 2 = b ^ 2 * v := by rw [mul_pow, Real.sq_sqrt hv]
  have hpos : 0 ≤ b * Real.sqrt v := mul_nonneg hb (Real.sqrt_nonneg _)
  nlinarith [mul_nonneg (sq_nonneg b) hv]

theorem lt_div_of_sqrt_mul_sqrt_lt {Q a t : ℝ} (hQ : 0 ≤ Q) (ht : 0 < t)
    (h : Real.sqrt Q * Real.sqrt t < a) : Q < a ^ 2 / t := by
  rw [← Real.sqrt_mul hQ] at h
  have ha : 0 < a := lt_of_le_of_lt (Real.sqrt_nonneg _) h
  rw [Real.sqrt_lt' ha] at h
  exact (lt_div_iff₀ ht).mpr h

end DifferentialGeometry.Analysis
