module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem forall_mem_Icc_of_completeOrder_bootstrap {α : Type*}
    [ConditionallyCompleteLinearOrder α]
    {a b : α} (hab : a ≤ b) (Strong Weak : α → Prop) (h0 : Strong a)
    (hSW : ∀ s, Strong s → Weak s)
    (hclosed : ∀ s ∈ Set.Ioc a b, (∀ r ∈ Set.Ico a s, Weak r) → Weak s)
    (hopen : ∀ s ∈ Set.Ico a b, Strong s → ∃ u, s < u ∧ ∀ r ∈ Set.Icc s u, Weak r)
    (himprove : ∀ s ∈ Set.Icc a b, (∀ r ∈ Set.Icc a s, Weak r) → Strong s) :
    ∀ s ∈ Set.Icc a b, Strong s := by
  classical
  let S : Set α := {s | s ∈ Set.Icc a b ∧ ∀ r ∈ Set.Icc a s, Weak r}
  have haS : a ∈ S := by
    refine ⟨⟨le_rfl, hab⟩, fun r hr => ?_⟩
    rw [le_antisymm hr.2 hr.1]
    exact hSW a h0
  have hne : S.Nonempty := ⟨a, haS⟩
  have hbdd : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  have hmax : ∀ s ∈ S, s ≤ sSup S := fun s hs => le_csSup hbdd hs
  have hlt' : ∀ r < sSup S, ∃ s ∈ S, r < s := fun r hr => exists_lt_of_lt_csSup hne hr
  have hac : a ≤ sSup S := hmax a haS
  have hcb : sSup S ≤ b := csSup_le hne fun s hs => hs.1.2
  generalize sSup S = c at hmax hlt' hac hcb
  have hlt : ∀ r ∈ Set.Ico a c, Weak r := fun r hr => by
    obtain ⟨s, hsS, hrs⟩ := hlt' r hr.2
    exact hsS.2 r ⟨hr.1, hrs.le⟩
  have hWc : Weak c := by
    rcases hac.eq_or_lt with h | h
    · rw [← h]
      exact hSW a h0
    · exact hclosed c ⟨h, hcb⟩ hlt
  have hcS : c ∈ S := by
    refine ⟨⟨hac, hcb⟩, fun r hr => ?_⟩
    rcases hr.2.eq_or_lt with h | h
    · rw [h]
      exact hWc
    · exact hlt r ⟨hr.1, h⟩
  have hStrongc : Strong c := himprove c ⟨hac, hcb⟩ hcS.2
  have hcb' : c = b := by
    by_contra hne'
    have hclt : c < b := lt_of_le_of_ne hcb hne'
    obtain ⟨u, hcu, hW⟩ := hopen c ⟨hac, hclt⟩ hStrongc
    have hmem : min u b ∈ S := by
      refine ⟨⟨le_min (hac.trans hcu.le) hab, min_le_right _ _⟩, fun r hr => ?_⟩
      rcases le_or_gt r c with h | h
      · exact hcS.2 r ⟨hr.1, h⟩
      · exact hW r ⟨h.le, hr.2.trans (min_le_left _ _)⟩
    have h1 := hmax _ hmem
    have h2 : c < min u b := lt_min hcu hclt
    exact (not_lt_of_ge h1) h2
  intro s hs
  refine himprove s hs fun r hr => ?_
  rw [hcb'] at hcS
  exact hcS.2 r ⟨hr.1, hr.2.trans hs.2⟩

end DifferentialGeometry.Analysis
