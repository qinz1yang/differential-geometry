module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

open Filter Set

theorem le_of_no_crossing {a b B C : ℝ} {f : ℝ → ℝ}
    (hBC : B < C) (hcont : ContinuousOn f (Set.Icc a b))
    (hno : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (∀ w ∈ Set.Icc u v, B ≤ f w) → f u ≤ max B (f a) → C ≤ f v → False) :
    ∀ t ∈ Set.Icc a b, f t ≤ C := by
  intro t ht
  by_contra hcon
  push Not at hcon
  have hat : a ≤ t := ht.1
  have htb : t ≤ b := ht.2
  have hsubT : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl htb
  have hTclosed : IsClosed (Set.Icc a t ∩ f ⁻¹' Set.Ici C) :=
    (hcont.mono hsubT).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hTcompact : IsCompact (Set.Icc a t ∩ f ⁻¹' Set.Ici C) :=
    IsCompact.of_isClosed_subset isCompact_Icc hTclosed Set.inter_subset_left
  have hTne : (Set.Icc a t ∩ f ⁻¹' Set.Ici C).Nonempty := ⟨t, ⟨hat, le_rfl⟩, hcon.le⟩
  obtain ⟨t0, ht0mem, ht0min⟩ := hTcompact.exists_isMinOn hTne continuousOn_id
  have ht0a : a ≤ t0 := ht0mem.1.1
  have ht0t : t0 ≤ t := ht0mem.1.2
  have ht0b : t0 ≤ b := le_trans ht0t htb
  have ht0C : C ≤ f t0 := ht0mem.2
  have hUclosed : IsClosed (Set.Icc a t0 ∩ f ⁻¹' Set.Iic B) :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl ht0b)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hUcompact : IsCompact (Set.Icc a t0 ∩ f ⁻¹' Set.Iic B) :=
    IsCompact.of_isClosed_subset isCompact_Icc hUclosed Set.inter_subset_left
  rcases Set.eq_empty_or_nonempty (Set.Icc a t0 ∩ f ⁻¹' Set.Iic B) with hUe | hUne
  · refine hno a t0 le_rfl ht0a ht0b ?_ (le_max_right _ _) ht0C
    intro w hw
    by_contra hlt
    push Not at hlt
    have hmem : w ∈ Set.Icc a t0 ∩ f ⁻¹' Set.Iic B := ⟨hw, hlt.le⟩
    rw [hUe] at hmem
    exact hmem.elim
  · obtain ⟨t1, ht1mem, ht1max⟩ := hUcompact.exists_isMaxOn hUne continuousOn_id
    have ht1a : a ≤ t1 := ht1mem.1.1
    have ht1t0 : t1 ≤ t0 := ht1mem.1.2
    have ht1B : f t1 ≤ B := ht1mem.2
    have ht1lt : t1 < t0 := by
      rcases lt_or_eq_of_le ht1t0 with h | h
      · exact h
      · rw [h] at ht1B
        linarith
    have habove : ∀ w : ℝ, t1 < w → w ≤ t0 → B < f w := by
      intro w h1 h2
      by_contra hw
      push Not at hw
      have hle : w ≤ t1 :=
        isMaxOn_iff.mp ht1max w ⟨⟨le_trans ht1a h1.le, h2⟩, hw⟩
      linarith
    have hBt1 : B ≤ f t1 := by
      have hsubIoc : Set.Ioc t1 t0 ⊆ Set.Icc a b := by
        intro w hw
        exact ⟨le_trans ht1a hw.1.le, le_trans hw.2 ht0b⟩
      have hcw : Filter.Tendsto f (nhdsWithin t1 (Set.Ioc t1 t0)) (nhds (f t1)) :=
        (hcont t1 ⟨ht1a, le_trans ht1t0 ht0b⟩).mono hsubIoc
      have hmem : Set.Ioc t1 t0 ∈ nhdsWithin t1 (Set.Ioi t1) := Ioc_mem_nhdsGT ht1lt
      have htend : Filter.Tendsto f (nhdsWithin t1 (Set.Ioi t1)) (nhds (f t1)) :=
        hcw.mono_left (nhdsWithin_le_of_mem hmem)
      refine ge_of_tendsto htend ?_
      filter_upwards [hmem] with w hw using (habove w hw.1 hw.2).le
    refine hno t1 t0 ht1a ht1t0 ht0b ?_ (le_trans ht1B (le_max_left _ _)) ht0C
    intro w hw
    rcases eq_or_lt_of_le hw.1 with h | h
    · rw [← h]
      exact hBt1
    · exact (habove w h hw.2).le

end DifferentialGeometry.Analysis
