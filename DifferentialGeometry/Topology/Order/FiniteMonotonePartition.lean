module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem exists_mem_Ioo_or_eq_of_strictMono {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) {σ H : ℝ} (h0 : t 0 ≤ σ) (hH : σ ≤ H) :
    (∃ i : Fin n, t i.castSucc < σ ∧ σ < t i.succ) ∨
      (t (Fin.last n) < σ ∧ σ < H) ∨
      (∃ i : Fin (n + 1), σ = t i) ∨ (t (Fin.last n) < H ∧ σ = H) := by
  classical
  have hmono : Monotone t := ht.monotone
  have hfirst : t 0 ≤ t (Fin.last n) := hmono (Fin.zero_le _)
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => t k ≤ σ)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have hiS : S.max' hS ∈ S := S.max'_mem hS
  have hi : t (S.max' hS) ≤ σ := (Finset.mem_filter.mp hiS).2
  have hmax : ∀ k, t k ≤ σ → k ≤ S.max' hS := fun k hk =>
    S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  rcases Fin.eq_castSucc_or_eq_last (S.max' hS) with ⟨j, hj⟩ | hj
  · rw [hj] at hi
    have hnext : σ < t j.succ := by
      by_contra hcon
      have hle := hmax j.succ (le_of_not_gt hcon)
      rw [hj] at hle
      exact absurd hle (not_le.mpr (Fin.castSucc_lt_succ (i := j)))
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact Or.inl ⟨j, hlt, hnext⟩
    · exact Or.inr (Or.inr (Or.inl ⟨j.castSucc, heq.symm⟩))
  · rw [hj] at hi
    rcases lt_or_eq_of_le hi with hlt | heq
    · rcases lt_or_eq_of_le hH with hσH | hσH
      · exact Or.inr (Or.inl ⟨hlt, hσH⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith [hlt, hσH, hfirst], hσH⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨Fin.last n, heq.symm⟩))

end DifferentialGeometry.Topology
