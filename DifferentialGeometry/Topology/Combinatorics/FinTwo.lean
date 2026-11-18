module

@[expose] public section

namespace Fin

theorem eq_zero_or_eq_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  refine Fin.cases (Or.inl rfl) (fun j => ?_) i
  exact Fin.cases (Or.inr rfl) (fun k => Fin.elim0 k) j

theorem eq_zero_or_eq_one_or_eq_two (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  refine Fin.cases (Or.inl rfl) (fun i => ?_) j
  refine Fin.cases (Or.inr (Or.inl rfl)) (fun k => ?_) i
  exact Fin.cases (Or.inr (Or.inr rfl)) (fun l => Fin.elim0 l) k

end Fin
