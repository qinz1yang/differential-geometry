module

public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem exists_sign_of_deriv_pos_or_neg {b : ℝ → ℝ} {T : ℝ}
    (h : (∀ t ∈ Ioo (-T) T, 0 < deriv b t) ∨ (∀ t ∈ Ioo (-T) T, deriv b t < 0)) :
    ∃ d : ℝ, d ^ 2 = 1 ∧ ∀ t ∈ Ioo (-T) T, 0 < d * deriv b t := by
  rcases h with h | h
  · exact ⟨1, by norm_num, fun t ht => by rw [one_mul]; exact h t ht⟩
  · exact ⟨-1, by norm_num, fun t ht => by linarith [h t ht]⟩

end DifferentialGeometry.Analysis
