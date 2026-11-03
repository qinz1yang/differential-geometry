module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry
namespace Topology

theorem exists_fin_succ_between_of_strictMono
    {n : ℕ} {t : Fin (n + 1) → ℝ} (_ht : StrictMono t)
    {a : Fin (n + 1)} {i : Fin n} (hai : a ≤ i.castSucc)
    {x : ℝ} (hx : x ∈ Set.Ioo (t a) (t i.succ)) (hne : x ∉ Set.range t) :
    ∃ j : Fin n, a ≤ j.castSucc ∧ j.castSucc ≤ i.castSucc ∧
      x ∈ Set.Ioo (t j.castSucc) (t j.succ) := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter fun j =>
      a ≤ j.castSucc ∧ j.castSucc ≤ i.castSucc ∧ t j.castSucc < x
  have ha_lt : a.val < n := lt_of_le_of_lt (Fin.le_def.mp hai) i.isLt
  let j0 : Fin n := ⟨a.val, ha_lt⟩
  have hj0cast : j0.castSucc = a := Fin.ext rfl
  have hS : S.Nonempty := by
    refine ⟨j0, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hj0cast]
    · rw [hj0cast]
      exact hai
    · rw [hj0cast]
      exact hx.1
  let j : Fin n := S.max' hS
  have hj : j ∈ S := S.max'_mem hS
  have hja : a ≤ j.castSucc := (Finset.mem_filter.mp hj).2.1
  have hji : j.castSucc ≤ i.castSucc := (Finset.mem_filter.mp hj).2.2.1
  have hjx : t j.castSucc < x := (Finset.mem_filter.mp hj).2.2.2
  refine ⟨j, hja, hji, hjx, ?_⟩
  by_contra hcon
  have hsucc_le : t j.succ ≤ x := le_of_not_gt hcon
  rcases lt_or_eq_of_le hsucc_le with hsucc_lt | hsucc_eq
  · rcases lt_or_eq_of_le hji with hjlt | hjeq
    · have hjval : j.val + 1 < n :=
          lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hjlt)) i.isLt
      let j' : Fin n := ⟨j.val + 1, hjval⟩
      have hj'cast : j'.castSucc = j.succ := Fin.ext rfl
      have hmem : j' ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hj'cast]
          exact hja.trans (Fin.castSucc_le_succ j)
        · rw [hj'cast]
          exact Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hjlt))
        · rw [hj'cast]
          exact hsucc_lt
      have hle : j' ≤ j := by
        simpa only [j] using S.le_max' j' hmem
      have hle' : j.val + 1 ≤ j.val := Fin.le_def.mp hle
      exact Nat.not_succ_le_self j.val hle'
    · have hsucc_eq_i : j.succ = i.succ :=
        Fin.ext (by simpa using congrArg Fin.val hjeq)
      exact (not_lt_of_ge hx.2.le) (hsucc_eq_i ▸ hsucc_lt)
  · exact hne ⟨j.succ, hsucc_eq⟩

end Topology
end DifferentialGeometry

end
