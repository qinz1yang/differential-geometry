module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem two_le_coe_add_one_of_three_le {r : ℕ∞} (hr : 3 ≤ r) : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 := by
  have h1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast (le_trans (by norm_num) hr : (1 : ℕ∞) ≤ r)
  calc (2 : ℕ∞ω) = 1 + 1 := one_add_one_eq_two.symm
    _ ≤ (r : ℕ∞ω) + 1 := add_le_add_left h1 1

end DifferentialGeometry.Analysis
