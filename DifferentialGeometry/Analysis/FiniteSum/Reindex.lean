module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open scoped BigOperators

theorem sixfold_sum_reindex
    (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
        ∑ E : Fin 3, ∑ F0 : Fin 3, F j0 j1 j2 j3 E F0) =
      (∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
        ∑ E : Fin 3, ∑ F0 : Fin 3, F A E B F0 C D) := by
  classical
  conv_lhs =>
    enter [2]; intro j0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E
    rw [Finset.sum_comm]

end DifferentialGeometry.Analysis
