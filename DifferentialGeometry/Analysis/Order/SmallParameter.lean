module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem exists_pos_lt_and_pow_le {R r c : ℝ} (hR : 0 < R) (hr : 0 < r) (hc : 0 < c) (p : ℕ)
    (hp : 1 ≤ p) : ∃ a : ℝ, 0 < a ∧ a < R ∧ a ≤ r ∧ a ^ p ≤ c := by
  set a := min (min (R / 2) (1 / 2)) (min c r) with ha
  have ha0 : 0 < a := lt_min (lt_min (by linarith) (by norm_num)) (lt_min hc hr)
  have ha1 : a ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hpow : a ^ p ≤ a := pow_le_of_le_one ha0.le (by linarith) (by omega)
  exact ⟨a, ha0, lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith),
    le_trans (min_le_right _ _) (min_le_right _ _),
    le_trans hpow (le_trans (min_le_right _ _) (min_le_left _ _))⟩

end DifferentialGeometry.Analysis
