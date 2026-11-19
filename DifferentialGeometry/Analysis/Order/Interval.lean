module

public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem mul_mem_Icc_of_sq_eq_one {s t T : ℝ} (hs : s ^ 2 = 1) (ht : t ∈ Icc (-T) T) :
    s * t ∈ Icc (-T) T := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · rwa [one_mul]
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem mul_mem_Ioo_of_sq_eq_one {s t T : ℝ} (hs : s ^ 2 = 1) (ht : t ∈ Ioo (-T) T) :
    s * t ∈ Ioo (-T) T := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · rwa [one_mul]
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

end DifferentialGeometry.Analysis
