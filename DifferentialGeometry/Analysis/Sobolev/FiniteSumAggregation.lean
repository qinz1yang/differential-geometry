module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

theorem sum_range_le_mul_sum_range_add_of_pointwise_le
    (a p q : ℕ) (K : ℝ) (Kc : ℕ → ℝ) (f w : ℕ → ℝ)
    (hK : 0 ≤ K) (hKc : ∀ i, 0 ≤ Kc i) (hw : ∀ j, 0 ≤ w j)
    (h : ∀ i, i ≤ a → f i ≤ K * w (i + p) + Kc i * (1 + ∑ j ∈ Finset.range (i + q), w j)) :
    ∑ i ∈ Finset.range (a + 1), f i ≤
      K * (∑ j ∈ Finset.range (a + 1 + p), w j) +
        (∑ i ∈ Finset.range (a + 1), Kc i) *
          (1 + ∑ j ∈ Finset.range (a + q), w j) := by
  have hpoint : ∑ i ∈ Finset.range (a + 1), f i ≤
      ∑ i ∈ Finset.range (a + 1),
        (K * w (i + p) + Kc i * (1 + ∑ j ∈ Finset.range (i + q), w j)) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    exact h i (by rw [Finset.mem_range] at hi; omega)
  have hsplit : ∑ i ∈ Finset.range (a + 1),
        (K * w (i + p) + Kc i * (1 + ∑ j ∈ Finset.range (i + q), w j)) =
      K * (∑ i ∈ Finset.range (a + 1), w (i + p)) +
        ∑ i ∈ Finset.range (a + 1),
          Kc i * (1 + ∑ j ∈ Finset.range (i + q), w j) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hfirst : ∑ i ∈ Finset.range (a + 1), w (i + p) ≤
      ∑ j ∈ Finset.range (a + 1 + p), w j := by
    have himage : ∑ i ∈ Finset.range (a + 1), w (i + p) =
        ∑ j ∈ (Finset.range (a + 1)).image (fun i => i + p), w j := by
      rw [Finset.sum_image]
      intro i _ j _ hij
      exact Nat.add_right_cancel hij
    rw [himage]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hw j)
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [Finset.mem_range] at hi ⊢
    omega
  have hsecond : ∑ i ∈ Finset.range (a + 1),
        Kc i * (1 + ∑ j ∈ Finset.range (i + q), w j) ≤
      (∑ i ∈ Finset.range (a + 1), Kc i) *
        (1 + ∑ j ∈ Finset.range (a + q), w j) := by
    have hinner : ∀ i, i ≤ a → (1 + ∑ j ∈ Finset.range (i + q), w j) ≤
        1 + ∑ j ∈ Finset.range (a + q), w j := by
      intro i hi
      have hsub : Finset.range (i + q) ⊆ Finset.range (a + q) := by
        intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hw j)
      linarith
    calc
      ∑ i ∈ Finset.range (a + 1),
          Kc i * (1 + ∑ j ∈ Finset.range (i + q), w j)
          ≤ ∑ i ∈ Finset.range (a + 1),
              Kc i * (1 + ∑ j ∈ Finset.range (a + q), w j) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            exact mul_le_mul_of_nonneg_left
              (hinner i (by rw [Finset.mem_range] at hi; omega)) (hKc i)
      _ = (∑ i ∈ Finset.range (a + 1), Kc i) *
            (1 + ∑ j ∈ Finset.range (a + q), w j) := by
            rw [Finset.sum_mul]
  calc
    ∑ i ∈ Finset.range (a + 1), f i
        ≤ K * (∑ i ∈ Finset.range (a + 1), w (i + p)) +
            ∑ i ∈ Finset.range (a + 1),
              Kc i * (1 + ∑ j ∈ Finset.range (i + q), w j) := by
          rw [← hsplit]
          exact hpoint
    _ ≤ K * (∑ j ∈ Finset.range (a + 1 + p), w j) +
          (∑ i ∈ Finset.range (a + 1), Kc i) *
            (1 + ∑ j ∈ Finset.range (a + q), w j) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hfirst hK) hsecond

end Sobolev
end Analysis
end DifferentialGeometry
