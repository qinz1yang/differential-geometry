module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem abs_sum_sub_sum_le_of_abs_sub_le
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (c f g : I → J → K → ℝ) {A : ℝ}
    (h : ∀ i j k, |f i j k - g i j k| ≤ A) :
    |(∑ i, ∑ j, ∑ k, c i j k * f i j k) -
      (∑ i, ∑ j, ∑ k, c i j k * g i j k)| ≤
      (∑ i, ∑ j, ∑ k, |c i j k|) * A := by
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    |∑ i, ∑ j, ∑ k, c i j k * (f i j k - g i j k)|
        ≤ ∑ i, ∑ j, ∑ k, |c i j k * (f i j k - g i j k)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, ∑ k, |c i j k| * A := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i j k) (abs_nonneg _)
    _ = _ := by simp_rw [Finset.sum_mul]

end DifferentialGeometry.Analysis
