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

theorem min_add_min_eq_min_add_of_nonneg {w x d : ℝ} (hw : 0 ≤ w) :
    min d (min d x + w) = min d (x + w) := by
  rcases le_total x d with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    rcases le_total (x + w) d with h2 | h2
    · rw [min_eq_left (le_add_of_nonneg_right hw), min_eq_right h2]
      linarith
    · rw [min_eq_left (le_add_of_nonneg_right hw), min_eq_left h2]

theorem left_dichotomy (B : ℝ → Prop) (σ : ℝ) :
    (∀ δ : ℝ, 0 < δ → ∃ v : ℝ, σ - δ < v ∧ v < σ ∧ B v) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, σ - δ < v → v < σ → ¬ B v := by
  by_cases h : ∀ δ : ℝ, 0 < δ → ∃ v : ℝ, σ - δ < v ∧ v < σ ∧ B v
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨δ, hδ, h⟩ := h
    exact ⟨δ, hδ, h⟩

theorem inter_Ici_subset_inter_Ici {x y a b : ℝ} (hab : a ≤ b) :
    Ico x y ∩ Ici b ⊆ Ico x y ∩ Ici a :=
  fun _ ht => ⟨ht.1, le_trans hab ht.2⟩

end DifferentialGeometry.Analysis.Order
