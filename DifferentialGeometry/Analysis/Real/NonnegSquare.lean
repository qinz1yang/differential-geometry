module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Real

theorem sq_sub_sq_eq_zero_iff {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) :
    a ^ 2 - ρ ^ 2 = 0 ↔ a = ρ := by
  rw [sub_eq_zero]
  exact pow_left_inj₀ ha hρ two_ne_zero

end DifferentialGeometry.Analysis.Real
