module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open scoped BigOperators

theorem prod_delta_eq {Idx : Type*} [DecidableEq Idx] {r : ℕ} (m n : Fin r → Idx) :
    (∏ s : Fin r, (if m s = n s then (1 : Real) else 0)) =
      (if m = n then 1 else 0) := by
  classical
  by_cases h : m = n
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    rw [ite_eq_right hs]

end DifferentialGeometry.Analysis
