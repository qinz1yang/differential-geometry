module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace DifferentialGeometry.Analysis

theorem sqrt_sum_sq_norm_le_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (f : ι → E) : Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ ∑ i, ‖f i‖ := by
  rw [Real.sqrt_le_iff]
  constructor
  · exact Finset.sum_nonneg (fun i _ => norm_nonneg _)
  · exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)

theorem sum_norm_le_sqrt_card_mul_sqrt_sum_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (f : ι → E) :
    (∑ i, ‖f i‖) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hsum : (0 : ℝ) ≤ ∑ i, ‖f i‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hcs : (∑ i, ‖f i‖) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset ι)) (f := fun i => ‖f i‖)
  calc
    (∑ i, ‖f i‖) ≤ Real.sqrt ((Fintype.card ι : ℝ) * ∑ i, ‖f i‖ ^ 2) :=
      Real.le_sqrt_of_sq_le hcs
    _ = Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ‖f i‖ ^ 2) := by
      rw [Real.sqrt_mul hcard]

end DifferentialGeometry.Analysis
