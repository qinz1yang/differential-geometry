module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter

namespace DifferentialGeometry.Analysis

theorem tendsto_mul_atTop_of_nat_succ_le_mul
    {c T σ : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hT2 : ∀ k, 2 ≤ T k)
    (hT : ∀ k : ℕ, (k : ℝ) + 1 ≤ c k * T k)
    (hσ : ∀ k, T k - 1 ≤ σ k) :
    Tendsto (fun k => c k * σ k) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_)
    ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_div_const
      two_pos)
  have h1 := hT k
  have h2 := hσ k
  have h3 := hT2 k
  have h4 := hc k
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.le,
    mul_nonneg h4.le (by nlinarith : (0 : ℝ) ≤ T k - 2)]

end DifferentialGeometry.Analysis
