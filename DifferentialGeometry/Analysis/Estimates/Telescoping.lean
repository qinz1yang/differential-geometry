module

public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace DifferentialGeometry.Analysis

theorem sum_le_of_succ_add_le {n : ℕ} (c : Fin (n + 1) → ℕ) (d k : Fin n → ℕ)
    (h : ∀ i, c i.succ + d i ≤ c i.castSucc + k i) :
    c (Fin.last n) + ∑ i, d i ≤ c 0 + ∑ i, k i := by
  revert c d k
  induction n with
  | zero => intro c d k h; simp
  | succ n ih =>
    intro c d k h
    have hp := ih (fun i => c i.castSucc) (fun i => d i.castSucc) (fun i => k i.castSucc)
      (fun i => h i.castSucc)
    have hl := h (Fin.last n)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    change c (Fin.last n).castSucc + ∑ i : Fin n, d i.castSucc ≤
      c 0 + ∑ i : Fin n, k i.castSucc at hp
    change c (Fin.last (n + 1)) + d (Fin.last n) ≤
      c (Fin.last n).castSucc + k (Fin.last n) at hl
    omega

end DifferentialGeometry.Analysis
