module

public import DifferentialGeometry.Topology.Order.FiniteMonotonePartition

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.Combinatorics

theorem exists_position_of_strictMono_fin {n : ℕ} {t : Fin (n + 1) → ℝ}
    (hmono : StrictMono t) (h0 : t 0 = 0) {T σ : ℝ} (hσ0 : 0 ≤ σ) (hσT : σ ≤ T) :
    (∃ i : Fin n, t i.castSucc < σ ∧ σ < t i.succ) ∨
      (t (Fin.last n) < σ ∧ σ < T) ∨
      (∃ m : Fin (n + 1), σ = t m) ∨ σ = T := by
  have h0' : t 0 ≤ σ := by
    rw [h0]
    exact hσ0
  rcases exists_mem_Ioo_or_eq_of_strictMono hmono h0' hσT with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h.2))

end DifferentialGeometry.Topology.Combinatorics
