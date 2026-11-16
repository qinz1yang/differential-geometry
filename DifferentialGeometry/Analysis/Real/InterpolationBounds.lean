module

public import Mathlib.Tactic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem interpolation_enclosure {t f c a u : ℝ} (hc : |f - t| < c) (hu : u ∈ Icc (0 : ℝ) 1) :
    |(1 - u) * t + u * f - t| < c ∧ (|(1 - u) * t + u * f| ≤ a → |t| < a + c) := by
  have heq : (1 - u) * t + u * f - t = u * (f - t) := by ring
  have hlt : |(1 - u) * t + u * f - t| < c := by
    rw [heq, abs_mul, abs_of_nonneg hu.1]
    calc u * |f - t| ≤ 1 * |f - t| := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
      _ < c := by rw [one_mul]; exact hc
  refine ⟨hlt, fun ha => ?_⟩
  have := abs_sub_abs_le_abs_sub ((1 - u) * t + u * f) t
  have h2 := abs_sub_comm ((1 - u) * t + u * f) t
  linarith [abs_sub_abs_le_abs_sub t ((1 - u) * t + u * f)]

theorem three_quarters_lt_interpolation_deriv {d u : ℝ} (hd : 3 / 4 < d) (hu : u ∈ Icc (0 : ℝ) 1) :
    3 / 4 < (1 - u) * 1 + u * d := by
  rcases eq_or_lt_of_le hu.2 with h | h
  · rw [h]; linarith
  · have : 0 ≤ u * (d - 3 / 4) := mul_nonneg hu.1 (by linarith)
    linarith

end DifferentialGeometry.Analysis
