module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace Analysis

open Finset
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem abs_sum_choose_bilin_le
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v w, |B v w| ≤ ‖v‖ * ‖w‖)
    (v : ℕ → E) {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ k, k ≤ n → ‖v k‖ ≤ C) :
    |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B (v i) (v (n - i))| ≤
      2 ^ n * C ^ 2 := by
  calc
    |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B (v i) (v (n - i))| ≤
        ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * B (v i) (v (n - i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C * C) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hin : i ≤ n := by
        simpa only [Nat.lt_succ_iff] using Finset.mem_range.mp hi
      have hni : n - i ≤ n := Nat.sub_le n i
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (n.choose i))]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (n.choose i))
      exact (hB (v i) (v (n - i))).trans
        (mul_le_mul (hv i hin) (hv (n - i) hni) (norm_nonneg _) hC)
    _ = 2 ^ n * C ^ 2 := by
      rw [← Finset.sum_mul]
      have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
      rw [hsum]
      ring

end Analysis
end DifferentialGeometry
