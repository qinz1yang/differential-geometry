module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Order

theorem disjoint_uIcc_of_not_mem {x₁ x₂ y₁ y₂ : ℝ}
    (h₁ : y₁ ∉ uIcc x₁ x₂) (h₂ : y₂ ∉ uIcc x₁ x₂)
    (h₃ : x₁ ∉ uIcc y₁ y₂) : Disjoint (uIcc x₁ x₂) (uIcc y₁ y₂) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  simp only [uIcc, mem_Icc, not_and_or, not_le] at *
  rcases le_total x₁ x₂ with hx | hx <;> rcases le_total y₁ y₂ with hy | hy <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hx, hy] at * <;>
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
    linarith [hz.1, hz.2, hz'.1, hz'.2]

end DifferentialGeometry.Analysis.Order
