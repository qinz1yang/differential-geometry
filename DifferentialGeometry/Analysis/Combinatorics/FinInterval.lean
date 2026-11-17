module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.FinInterval

def reverseEquiv {m : ℕ} (first last : Fin (m + 1)) (h : first ≤ last) :
    Fin (last.val - first.val + 1) ≃ {j : Fin (m + 1) // first ≤ j ∧ j ≤ last} where
  toFun k :=
    ⟨⟨last.val - k.val, by omega⟩, by
      have hk := k.isLt
      have hfl : first.val ≤ last.val := h
      change first.val ≤ last.val - k.val ∧ last.val - k.val ≤ last.val
      omega⟩
  invFun x :=
    ⟨last.val - x.val.val, by
      have hf := x.property.1
      have hl := x.property.2
      change first.val ≤ x.val.val at hf
      change x.val.val ≤ last.val at hl
      omega⟩
  left_inv k := by
    apply Fin.ext
    change last.val - (last.val - k.val) = k.val
    have hk := k.isLt
    have hfl : first.val ≤ last.val := h
    omega
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change last.val - (last.val - x.val.val) = x.val.val
    have hf := x.property.1
    have hl := x.property.2
    change first.val ≤ x.val.val at hf
    change x.val.val ≤ last.val at hl
    omega

theorem exists_prefix_lt {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    {T : ℝ} (h0 : t 0 < T) :
    ∃ k : Fin (m + 1), ∀ j, j ≤ k ↔ t j < T := by
  classical
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun j => t j < T)
  have hS : S.Nonempty := ⟨0, by simp [S, h0]⟩
  refine ⟨S.max' hS, fun j => ⟨?_, ?_⟩⟩
  · intro hj
    have hmax : t (S.max' hS) < T := by
      have hmem := Finset.max'_mem S hS
      simpa [S] using hmem
    exact (ht.monotone hj).trans_lt hmax
  · intro hj
    exact Finset.le_max' S j (by simp [S, hj])

theorem fin_castSucc_succAbove_castSucc_of_ne {m : Nat} (j k : Fin (m + 2)) (hkj : k ≠ j) :
    ((j.castSucc).succAbove k).castSucc =
      (j.castSucc.succ).succAbove k.castSucc := by
  apply Fin.ext
  simp only [Fin.val_castSucc, Fin.succAbove]
  split_ifs <;> simp_all <;> omega

theorem fin_succ_succAbove_succ {m : Nat} (j k : Fin (m + 2)) :
    ((j.castSucc).succAbove k).succ =
      (j.castSucc.succ).succAbove k.succ := by
  apply Fin.ext
  simp only [Fin.val_succ, Fin.succAbove]
  split_ifs
  all_goals simp_all
  omega

end DifferentialGeometry.FinInterval
