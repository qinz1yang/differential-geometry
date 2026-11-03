module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Order

theorem first_exit_le_of_conditional_chain {α : Type*} [ConditionallyCompleteLinearOrder α]
    {f b : ℝ → α} {a σ : ℝ} {X : α} (ha : a ≤ σ)
    (hbud : ∀ s ∈ Icc a σ, b s < X)
    (hchain : ∀ s ∈ Icc a σ, (∀ s' ∈ Ioc s σ, f s' < X) → f s ≤ b s)
    (husc : ∀ s ∈ Ioc a σ, (∀ s' ∈ Icc s σ, f s' < X) →
      ∃ s₁ ∈ Ico a s, ∀ s' ∈ Icc s₁ s, f s' < X) :
    ∀ s ∈ Icc a σ, f s ≤ b s := by
  let S : Set ℝ := {s | a ≤ s ∧ s ≤ σ ∧ ∀ s' ∈ Icc s σ, f s' < X}
  have hσle : f σ ≤ b σ := hchain σ ⟨ha, le_rfl⟩ (by
    intro t ht
    exact (not_lt_of_ge ht.2 ht.1).elim)
  have hσX : f σ < X := lt_of_le_of_lt hσle (hbud σ ⟨ha, le_rfl⟩)
  have hσS : σ ∈ S := by
    refine ⟨ha, le_rfl, fun s' hs' => ?_⟩
    have h : s' = σ := le_antisymm hs'.2 hs'.1
    rwa [h]
  have hne : S.Nonempty := ⟨σ, hσS⟩
  have hbdd : BddBelow S := ⟨a, fun s hs => hs.1⟩
  have haS : a ≤ sInf S := le_csInf hne fun s hs => hs.1
  have hSσ : sInf S ≤ σ := csInf_le hbdd hσS
  have hup : ∀ s' ∈ Ioc (sInf S) σ, f s' < X := by
    intro s' hs'
    obtain ⟨s, hsS, hss'⟩ := exists_lt_of_csInf_lt hne hs'.1
    exact hsS.2.2 s' ⟨hss'.le, hs'.2⟩
  have hSlt : f (sInf S) < X :=
    lt_of_le_of_lt (hchain _ ⟨haS, hSσ⟩ hup) (hbud _ ⟨haS, hSσ⟩)
  have hSeq : sInf S = a := by
    by_contra hne'
    have hlt : a < sInf S := lt_of_le_of_ne haS (Ne.symm hne')
    obtain ⟨s₁, hs₁, hnear⟩ := husc _ ⟨hlt, hSσ⟩ fun s' hs' => by
      rcases hs'.1.lt_or_eq with h | h
      · exact hup s' ⟨h, hs'.2⟩
      · rw [← h]
        exact hSlt
    have hs₁S : s₁ ∈ S := by
      refine ⟨hs₁.1, hs₁.2.le.trans hSσ, fun s' hs' => ?_⟩
      rcases le_or_gt s' (sInf S) with h | h
      · exact hnear s' ⟨hs'.1, h⟩
      · exact hup s' ⟨h, hs'.2⟩
    have := csInf_le hbdd hs₁S
    linarith [hs₁.2]
  intro s hs
  refine hchain s hs fun s' hs' => hup s' ⟨?_, hs'.2⟩
  rw [hSeq]
  exact hs.1.trans_lt hs'.1

end DifferentialGeometry.Analysis.Order
