module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Order.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

theorem succ_le_of_castSucc_lt {n : ℕ} {α : Type*} [Preorder α] {f : Fin (n + 1) → α}
    (hf : StrictMono f) {i j : Fin n} (h : i.castSucc < j.castSucc) :
    f i.succ ≤ f j.castSucc := by
  apply hf.monotone
  rw [Fin.le_def]
  have h' := h
  rw [Fin.lt_def] at h'
  simp only [Fin.val_succ, Fin.val_castSucc] at h' ⊢
  omega

namespace Calculus

theorem exists_slab_between_of_strictMono
    {m : ℕ} {time : Fin (m + 1) → ℝ} (hmono : StrictMono time)
    (h0 : time 0 = 0) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < time (Fin.last m)) :
    ∃ (j : Fin m) (t : ℝ), time j.castSucc < t ∧ t < time j.succ ∧ σ ≤ t := by
  classical
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => σ < time k)
  have hS : S.Nonempty := ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
  have hkS : S.min' hS ∈ S := S.min'_mem hS
  have hk : σ < time (S.min' hS) := (Finset.mem_filter.mp hkS).2
  have hk0 : S.min' hS ≠ 0 := by
    intro h
    rw [h, h0] at hk
    linarith
  obtain ⟨j, hj⟩ : ∃ j : Fin m, S.min' hS = j.succ :=
    ⟨(S.min' hS).pred hk0, (Fin.succ_pred _ hk0).symm⟩
  have hjle : time j.castSucc ≤ σ := by
    by_contra hlt
    have hmem : j.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
    have hle := S.min'_le _ hmem
    rw [hj] at hle
    exact absurd hle (not_le.mpr (Fin.castSucc_lt_succ (i := j)))
  have hlt := hmono (Fin.castSucc_lt_succ (i := j))
  rw [hj] at hk
  refine ⟨j, (σ + time j.succ) / 2, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Icc_of_mem_Ioo_of_strictMono_fin
    {m : ℕ} {time : Fin (m + 1) → ℝ} (hmono : StrictMono time)
    (h0 : time 0 = 0) {H : ℝ} (hH : time (Fin.last m) ≤ H)
    {e : Fin m} {t : ℝ} (ht : time e.castSucc < t ∧ t < time e.succ) :
    t ∈ Set.Icc 0 H := by
  have h1 : time 0 ≤ time e.castSucc := hmono.monotone (Fin.zero_le _)
  have h2 : time e.succ ≤ time (Fin.last m) := hmono.monotone (Fin.le_last _)
  rw [h0] at h1
  exact ⟨h1.trans ht.1.le, ht.2.le.trans (h2.trans hH)⟩

end Calculus

end DifferentialGeometry.Analysis
