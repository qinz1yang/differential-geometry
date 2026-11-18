module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem withTop_natCast_add_two (k : ℕ) : (((k : ℕ∞) : ℕ∞ω) + 2) = ((k + 2 : ℕ) : ℕ∞ω) := by
  push_cast
  rfl

theorem withTop_natCast_add_one (k : ℕ) : (((k : ℕ∞) : ℕ∞ω) + 1) = ((k + 1 : ℕ) : ℕ∞ω) := by
  push_cast
  rfl

theorem two_le_natCast_sub_two_enat (K : ℕ) (hK : 4 ≤ K) : (2 : ℕ∞) ≤ ((K - 2 : ℕ) : ℕ∞) := by
  exact_mod_cast (show 2 ≤ K - 2 by omega)

end DifferentialGeometry.Analysis
