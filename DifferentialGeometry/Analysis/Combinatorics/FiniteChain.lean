module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.FiniteChain

theorem sum_fin_add_add_eq_endpoints_add_adjacent {n : ℕ} (L M R : Fin (n + 1) → ℝ) :
    (∑ j, (L j + M j + R j)) =
      L (Fin.last n) + (∑ j, M j) +
        (∑ i : Fin n, (R i.succ + L i.castSucc)) + R 0 := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun j : Fin (n + 1) => L j)]
  rw [Fin.sum_univ_succ (fun j : Fin (n + 1) => R j)]
  ring

end DifferentialGeometry.FiniteChain
