module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Estimates

theorem sum_range_mul_sum_range_succ_add_le (a b : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ l, 0 ≤ b l) (n : ℝ) (hn : 0 ≤ n) (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), a (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), b l) +
      n * (∑ i ∈ Finset.range (j + 1), a i * ∑ l ∈ Finset.range (j + 1 - i), b (l + 1)) ≤
    (n + 1) * ∑ i ∈ Finset.range (j + 1 + 1), a i *
      ∑ l ∈ Finset.range (j + 1 + 1 - i), b l := by
  classical
  set D : ℝ := ∑ i ∈ Finset.range (j + 1 + 1), a i *
    ∑ l ∈ Finset.range (j + 1 + 1 - i), b l with hD_def
  have hcell_nn : ∀ i, 0 ≤ a i * ∑ l ∈ Finset.range (j + 1 + 1 - i), b l := by
    intro i
    exact mul_nonneg (ha i) (Finset.sum_nonneg (fun l _ => hb l))
  have hD_nn : 0 ≤ D := Finset.sum_nonneg (fun i _ => hcell_nn i)
  have hWshift : ∀ m : ℕ,
      (∑ l ∈ Finset.range m, b (l + 1)) ≤ ∑ l ∈ Finset.range (m + 1), b l := by
    intro m
    rw [Finset.sum_range_succ' (fun l => b l) m]
    exact le_add_of_nonneg_right (hb 0)
  have hA : (∑ i ∈ Finset.range (j + 1),
        a (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), b l) ≤ D := by
    rw [hD_def]
    rw [Finset.sum_range_succ'
      (fun i => a i * ∑ l ∈ Finset.range (j + 1 + 1 - i), b l) (j + 1)]
    refine le_trans ?_ (le_add_of_nonneg_right (hcell_nn 0))
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hile : i ≤ j := by simp only [Finset.mem_range] at hi; omega
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (ha (i + 1))
    rw [show j + 1 + 1 - (i + 1) = j + 1 - i from by omega]
  have hB : (∑ i ∈ Finset.range (j + 1),
        a i * ∑ l ∈ Finset.range (j + 1 - i), b (l + 1)) ≤ D := by
    rw [hD_def]
    rw [Finset.sum_range_succ
      (fun i => a i * ∑ l ∈ Finset.range (j + 1 + 1 - i), b l) (j + 1)]
    refine le_trans ?_ (le_add_of_nonneg_right (hcell_nn (j + 1)))
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hile : i ≤ j := by simp only [Finset.mem_range] at hi; omega
    refine mul_le_mul_of_nonneg_left ?_ (ha i)
    refine le_trans (hWshift (j + 1 - i)) (le_of_eq ?_)
    rw [show j + 1 - i + 1 = j + 1 + 1 - i from by omega]
  calc
    (∑ i ∈ Finset.range (j + 1), a (i + 1) * ∑ l ∈ Finset.range (j + 1 - i), b l) +
        n * (∑ i ∈ Finset.range (j + 1),
          a i * ∑ l ∈ Finset.range (j + 1 - i), b (l + 1))
        ≤ D + n * D := by
          exact add_le_add hA (mul_le_mul_of_nonneg_left hB hn)
    _ = (n + 1) * D := by ring

end DifferentialGeometry.Analysis.Estimates
