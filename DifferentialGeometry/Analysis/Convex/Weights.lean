module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Convex

open scoped BigOperators

def cutWeightNumerator {ι X : Type*} [DecidableEq ι] (a : ι → X → ℝ) (i0 : ι) (i : ι) (x : X) : ℝ :=
  if i = i0 then a i0 x else (1 - a i0 x) * a i x

theorem one_half_le_sum_cutWeightNumerator {ι X : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → X → ℝ} {i0 : ι} {x : X}
    (hbase : a i0 x ∈ Set.Icc (0 : ℝ) 1)
    (hnn : ∀ i, 0 ≤ a i x) (hcover : ∃ i, a i x = 1) :
    (1 / 2 : ℝ) ≤ ∑ i, cutWeightNumerator a i0 i x := by
  classical
  have hrawnn : ∀ i, 0 ≤ cutWeightNumerator a i0 i x := by
    intro i
    by_cases hi : i = i0
    · subst i
      simpa only [cutWeightNumerator, ite_true] using hbase.1
    · rw [cutWeightNumerator, ite_eq_right hi]
      exact mul_nonneg (sub_nonneg.mpr hbase.2) (hnn i)
  by_cases hhalf : (1 / 2 : ℝ) ≤ a i0 x
  · exact hhalf.trans (by
      simpa only [cutWeightNumerator, ite_true] using
        (Finset.single_le_sum (fun j _ => hrawnn j) (Finset.mem_univ i0)))
  · obtain ⟨j, hj⟩ := hcover
    have hji : j ≠ i0 := by
      intro h
      subst j
      linarith
    have hjraw : (1 / 2 : ℝ) ≤ cutWeightNumerator a i0 j x := by
      rw [cutWeightNumerator, ite_eq_right hji, hj, mul_one]
      linarith
    exact hjraw.trans
      (Finset.single_le_sum (fun q _ => hrawnn q) (Finset.mem_univ j))

end Convex
end Analysis
end DifferentialGeometry
