module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Order

theorem exists_minimal_bad {n : ℕ} (P : Fin n → Prop)
    (h : ∃ i, ¬ P i) : ∃ i, ¬ P i ∧ ∀ j, j < i → P j := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => ¬ P i
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  · intro j hj
    by_contra hP
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hP
    exact not_lt_of_ge (Finset.min'_le S j hjS) hj


theorem exists_common_eps {m : ℕ} (e : Fin (m + 1) → ℝ) (he : ∀ i, 0 < e i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ e i := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty e, ?_,
    fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty e
  rw [hi]
  exact he i

end DifferentialGeometry.Analysis.Order
