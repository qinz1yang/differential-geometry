module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem sum_le_half {n : ℕ} (f : Fin n → ℝ) {e : ℝ} (he : 0 < e)
    (hf : ∀ i, f i ≤ e / (2 * ((n : ℝ) + 1))) : ∑ i, f i ≤ e / 2 := by
  calc ∑ i, f i ≤ ∑ _i : Fin n, e / (2 * ((n : ℝ) + 1)) := Finset.sum_le_sum fun i _ => hf i
    _ = (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by simp
    _ ≤ e / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

end DifferentialGeometry.Analysis
