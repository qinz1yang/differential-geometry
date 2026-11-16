module

@[expose] public section

namespace Fin

theorem eq_zero_or_eq_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  refine Fin.cases (Or.inl rfl) (fun j => ?_) i
  exact Fin.cases (Or.inr rfl) (fun k => Fin.elim0 k) j

end Fin
