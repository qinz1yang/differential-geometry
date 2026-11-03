module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

theorem sum_range_mul_sum_range_le_sum_antidiagonal {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {k l i : ℕ} (h : k + l ≤ i) :
    (∑ j ∈ Finset.range (k + 1), a j) * (∑ q ∈ Finset.range (l + 1), a q) ≤
      ∑ j ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1 - j), a j * a q := by
  rw [Finset.sum_mul]
  calc
    ∑ j ∈ Finset.range (k + 1), a j * ∑ q ∈ Finset.range (l + 1), a q
        ≤ ∑ j ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (i + 1 - j), a j * a q := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          have hinner : (∑ q ∈ Finset.range (l + 1), a q) ≤
              ∑ q ∈ Finset.range (i + 1 - j), a q := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => ha q)
            intro q hq
            rw [Finset.mem_range] at hq ⊢
            omega
          calc
            a j * ∑ q ∈ Finset.range (l + 1), a q
                ≤ a j * ∑ q ∈ Finset.range (i + 1 - j), a q :=
                  mul_le_mul_of_nonneg_left hinner (ha j)
            _ = ∑ q ∈ Finset.range (i + 1 - j), a j * a q := by
                  rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1 - j), a j * a q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => ?_)
          · intro j hj
            rw [Finset.mem_range] at hj ⊢
            omega
          · exact Finset.sum_nonneg (fun q _ => mul_nonneg (ha j) (ha q))

end Calculus
end Analysis
end DifferentialGeometry
