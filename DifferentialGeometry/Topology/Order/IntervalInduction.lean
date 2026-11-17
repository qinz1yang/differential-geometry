module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem backward_induction (r t : ℝ) (hrt : r ≤ t) (S : Set ℝ) (ht : t ∈ S)
    (hopen : ∀ s ∈ S, r < s → s ≤ t → ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioc (s - δ) s, r ≤ σ → σ ∈ S)
    (hclosed : ∀ s ∈ Icc r t, (∀ σ ∈ Ioc s t, σ ∈ S) → s ∈ S) :
    ∀ s ∈ Icc r t, s ∈ S := by
  let T : Set ℝ := {s | s ∈ Icc r t ∧ ∀ σ ∈ Icc s t, σ ∈ S}
  have htT : t ∈ T := ⟨⟨hrt, le_rfl⟩, fun σ hσ => by rw [le_antisymm hσ.2 hσ.1]; exact ht⟩
  have hbdd : BddBelow T := ⟨r, fun s hs => hs.1.1⟩
  have hne : T.Nonempty := ⟨t, htT⟩
  have hmr : r ≤ sInf T := le_csInf hne (fun s hs => hs.1.1)
  have hmt : sInf T ≤ t := csInf_le hbdd htT
  have hgt : ∀ σ ∈ Ioc (sInf T) t, σ ∈ S := by
    intro σ hσ
    obtain ⟨s', hs'T, hs'σ⟩ := exists_lt_of_csInf_lt hne hσ.1
    exact hs'T.2 σ ⟨hs'σ.le, hσ.2⟩
  have hmS : sInf T ∈ S := hclosed _ ⟨hmr, hmt⟩ hgt
  have hmT : sInf T ∈ T := ⟨⟨hmr, hmt⟩, fun σ hσ => by
    rcases eq_or_lt_of_le hσ.1 with h | h
    · rw [← h]; exact hmS
    · exact hgt σ ⟨h, hσ.2⟩⟩
  have hmeq : sInf T = r := by
    by_contra hne'
    have hlt : r < sInf T := lt_of_le_of_ne hmr (Ne.symm hne')
    obtain ⟨δ, hδ, hδS⟩ := hopen _ hmS hlt hmt
    have hm'm : max r (sInf T - δ / 2) < sInf T := max_lt hlt (by linarith)
    have hm'T : max r (sInf T - δ / 2) ∈ T := ⟨⟨le_max_left _ _, hm'm.le.trans hmt⟩, fun σ hσ => by
      rcases le_or_gt σ (sInf T) with h | h
      · exact hδS σ ⟨by have := le_max_right r (sInf T - δ / 2); linarith [hσ.1], h⟩
          ((le_max_left _ _).trans hσ.1)
      · exact hgt σ ⟨h, hσ.2⟩⟩
    exact absurd (csInf_le hbdd hm'T) (not_le.2 hm'm)
  intro s hs
  have hrT : r ∈ T := hmeq ▸ hmT
  exact hrT.2 s hs

end DifferentialGeometry.Topology
