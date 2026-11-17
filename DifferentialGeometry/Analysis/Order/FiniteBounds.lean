module

public import Mathlib.Order.MinMax
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem exists_pos_lower_bound_finite (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) (J : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ j ≤ J, δ₀ ≤ f j := by
  induction J with
  | zero => exact ⟨f 0, hf 0, fun j hj => by rw [Nat.le_zero.mp hj]⟩
  | succ J ih =>
    obtain ⟨δ₀, hδ, hle⟩ := ih
    refine ⟨min δ₀ (f (J + 1)), lt_min hδ (hf _), fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (J + 1) with h | h
    · exact (min_le_left _ _).trans (hle j (Nat.lt_succ_iff.mp h))
    · rw [show j = J + 1 from le_antisymm hj h]
      exact min_le_right _ _

end DifferentialGeometry.Analysis
