module

public import Mathlib.Data.Nat.Init

@[expose] public section

namespace DifferentialGeometry.Topology.Combinatorics

theorem exists_measure_eq_zero_of_step {α : Type*} (m : α → ℕ) (P : α → Prop)
    (step : ∀ a, m a ≠ 0 → P a → ∃ b, m b < m a ∧ P b) (a : α) (ha : P a) :
    ∃ b, m b = 0 ∧ P b := by
  have h : ∀ n, ∀ a, m a = n → P a → ∃ b, m b = 0 ∧ P b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a haeq ha
      by_cases hzero : m a = 0
      · exact ⟨a, hzero, ha⟩
      · obtain ⟨b, hlt, hb⟩ := step a hzero ha
        exact ih (m b) (haeq ▸ hlt) b rfl hb
  exact h (m a) a rfl ha

end DifferentialGeometry.Topology.Combinatorics
