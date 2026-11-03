module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem half_mul_le_of_le_sub_of_sq_le {c σ t τ n ρ : ℝ} (hc : 0 < c)
    (hage : c * t - τ ≤ n ^ 2) (hn : n ^ 2 ≤ ρ ^ 2) (h4 : 4 * ρ ^ 2 ≤ c * σ)
    (ht : 3 / 4 * σ < t) (hτ : τ / c ≤ σ) : c * σ / 2 ≤ τ ∧ τ ≤ c * σ := by
  have h1 := mul_lt_mul_of_pos_left ht hc
  rw [div_le_iff₀ hc] at hτ
  constructor
  · linarith only [h1, hage, hn, h4]
  · linarith only [hτ]

end DifferentialGeometry.Analysis
