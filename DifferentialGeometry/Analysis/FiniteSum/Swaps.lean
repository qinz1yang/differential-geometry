module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic

@[expose] public section


noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis

variable {Idx : Type*} [Fintype Idx]

theorem sum_four_swap_first_second
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, F a b c d) =
      ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, F b a c d := by
  rw [Finset.sum_comm]

end DifferentialGeometry.Analysis
