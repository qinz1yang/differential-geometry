module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry.Analysis

theorem weightedSum_eq_zero_of_injective_linearMap
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ι : Type*} [Fintype ι] (L L' : V →ₗ[ℝ] W) (hL : Function.Injective L)
    (μ : ι → ℝ) (v v' : ι → V) (h : ∀ i, μ i ≠ 0 → L (v i) = L' (v' i))
    (hzero : ∑ i, μ i • v' i = 0) : ∑ i, μ i • v i = 0 := by
  have hsum : L (∑ i, μ i • v i) = 0 := by
    calc
      L (∑ i, μ i • v i) = ∑ i, μ i • L (v i) := by
        rw [map_sum]
        simp only [map_smul]
      _ = ∑ i, μ i • L' (v' i) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : μ i = 0
        · simp only [hi, zero_smul]
        · rw [h i hi]
      _ = L' (∑ i, μ i • v' i) := by
        rw [map_sum]
        simp only [map_smul]
      _ = 0 := by rw [hzero, map_zero]
  exact hL (by rw [hsum, map_zero])

end DifferentialGeometry.Analysis
