module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis

theorem sum_mul_pos {X : Type*} {J : Type*} [Fintype J] (β ψ : J → X → ℝ)
    (hβnn : ∀ j u, 0 ≤ β j u)
    {c : X} (hpos : ∀ j, 0 < β j c → 0 < ψ j c) {j₀ : J} (hj₀ : 0 < β j₀ c) :
    0 < ∑ j, β j c * ψ j c := by
  classical
  have hle : ∀ j, 0 ≤ β j c * ψ j c := by
    intro j
    rcases (hβnn j c).eq_or_lt with hj | hj
    · rw [← hj, zero_mul]
    · exact (mul_pos hj (hpos j hj)).le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, β j c * ψ j c := Finset.sum_nonneg fun j _ => hle j
  linarith [mul_pos hj₀ (hpos j₀ hj₀)]

end DifferentialGeometry.Analysis
