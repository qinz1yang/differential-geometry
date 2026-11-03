module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem continuation_on_Icc {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b) (_ha : P a)
    (hclosed : ∀ t ∈ Icc a b, (∀ s ∈ Ico a t, P s) → P t)
    (hlocal : ∀ t ∈ Ico a b, P t →
      ∃ ε > 0, ∀ s ∈ Icc t (min b (t + ε)), P s) : P b := by
  classical
  let A : Set ℝ := {t | t ∈ Icc a b ∧ ∀ s ∈ Ico a t, P s}
  have hmemA : a ∈ A := ⟨⟨le_rfl, hab⟩, by intro s hs; exact absurd hs.2 (not_lt_of_ge hs.1)⟩
  have hne : A.Nonempty := ⟨a, hmemA⟩
  have hbdd : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  have hTa : a ≤ sSup A := le_csSup hbdd hmemA
  have hTs : sSup A ≤ b := csSup_le hne fun t ht => ht.1.2
  have hT : sSup A ∈ A := by
    refine ⟨⟨hTa, hTs⟩, ?_⟩
    intro s hs
    obtain ⟨t, htA, hst⟩ := exists_lt_of_lt_csSup hne hs.2
    exact htA.2 s ⟨hs.1, hst⟩
  have hPT : P (sSup A) := hclosed (sSup A) hT.1 hT.2
  rcases hTs.lt_or_eq with hlt | heq
  · exfalso
    obtain ⟨ε, hε, hPε⟩ := hlocal (sSup A) ⟨hTa, hlt⟩ hPT
    let U : ℝ := min b (sSup A + ε)
    have hTU : sSup A < U := lt_min hlt (lt_add_of_pos_right _ hε)
    have hUA : U ∈ A := by
      refine ⟨⟨hTa.trans hTU.le, min_le_left _ _⟩, ?_⟩
      intro s hs
      rcases lt_or_ge s (sSup A) with hst | hts
      · exact hT.2 s ⟨hs.1, hst⟩
      · exact hPε s ⟨hts, hs.2.le⟩
    exact absurd (le_csSup hbdd hUA) (not_le.mpr hTU)
  · rw [← heq]
    exact hPT

end DifferentialGeometry.Topology
