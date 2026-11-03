module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem eventually_sub_div_le_of_pos {Tn σ R : ℕ → ℝ} {a : ℝ}
    (hR : ∀ n, 0 < R n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in Filter.atTop, Tn n - a ≤ σ n - T / R n)
    (B : ℝ) : ∀ᶠ n in Filter.atTop, Tn n - a ≤ σ n - B / R n := by
  rcases lt_or_ge 0 B with hB | hB
  · exact hwin B hB
  · exact (hwin 1 one_pos).mono fun n hn => by
      have h1 : B / R n ≤ 1 / R n := div_le_div_of_nonneg_right (by linarith) (hR n).le
      linarith

end DifferentialGeometry.Analysis
