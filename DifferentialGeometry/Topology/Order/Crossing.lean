module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_eq_Icc_of_isClosed_transverse {T : Set ℝ} {a b : ℝ} (hab : a < b)
    (hT : IsClosed T) (haT : ∃ δ > 0, Icc a (a + δ) ⊆ T) (hbT : b ∉ T)
    (htrans : ∀ s ∈ Icc a b, s ∈ T → (∀ ε > 0, ∃ s' ∈ Ioo (s - ε) (s + ε), s' ∉ T) →
      ∃ δ > 0, (∀ s' ∈ Ioo (s - δ) s, s' ∈ T) ∧ (∀ s' ∈ Ioo s (s + δ), s' ∉ T)) :
    ∃ h ∈ Ioo a b, (∀ s ∈ Icc a b, s ∈ T ↔ s ≤ h) ∧
      ∀ s ∈ Icc a b, (s ∈ T ∧ ∀ ε > 0, ∃ s' ∈ Ioo (s - ε) (s + ε), s' ∉ T) ↔ s = h := by
  obtain ⟨δ₀, hδ₀, hδ₀T⟩ := haT
  set C : Set ℝ := T ∩ Icc a b with hCdef
  have hC : IsCompact C := isCompact_Icc.inter_left hT
  have hCne : C.Nonempty := ⟨a, hδ₀T ⟨le_rfl, by linarith⟩, le_rfl, hab.le⟩
  set h : ℝ := sSup C with hhdef
  have hhC : h ∈ C := hC.sSup_mem hCne
  have hle : ∀ s ∈ C, s ≤ h := fun s hs => le_csSup hC.bddAbove hs
  have hhb : h < b := lt_of_le_of_ne hhC.2.2 (fun hhb => hbT (hhb ▸ hhC.1))
  have hah : a < h := by
    have hmem : min (a + δ₀) b ∈ C :=
      ⟨hδ₀T ⟨le_min (by linarith) hab.le, min_le_left _ _⟩,
        le_min (by linarith) hab.le, min_le_right _ _⟩
    have := hle _ hmem
    rcases min_choice (a + δ₀) b with hm | hm <;> rw [hm] at this <;> linarith
  have hbdry : ∀ ε > 0, ∃ s' ∈ Ioo (h - ε) (h + ε), s' ∉ T := by
    intro ε hε
    refine ⟨min (h + ε / 2) b, ⟨?_, ?_⟩, fun hs' => ?_⟩
    · rcases min_choice (h + ε / 2) b with hm | hm <;> rw [hm] <;> linarith
    · exact (min_le_left _ _).trans_lt (by linarith)
    · have hmem : min (h + ε / 2) b ∈ C :=
        ⟨hs', by rcases min_choice (h + ε / 2) b with hm | hm <;> rw [hm] <;> linarith,
          min_le_right _ _⟩
      have := hle _ hmem
      rcases min_choice (h + ε / 2) b with hm | hm <;> rw [hm] at this <;> linarith
  have hfill : ∀ s ∈ Icc a h, s ∈ T := by
    intro s hs
    by_contra hsT
    set C' : Set ℝ := T ∩ Icc s b with hC'def
    have hC' : IsCompact C' := isCompact_Icc.inter_left hT
    have hC'ne : C'.Nonempty := ⟨h, hhC.1, hs.2, hhC.2.2⟩
    set s₂ : ℝ := sInf C' with hs₂def
    have hs₂C : s₂ ∈ C' := hC'.sInf_mem hC'ne
    have hge : ∀ u ∈ C', s₂ ≤ u := fun u hu => csInf_le hC'.bddBelow hu
    have hss₂ : s < s₂ := lt_of_le_of_ne hs₂C.2.1 (fun he => hsT (he ▸ hs₂C.1))
    have hs₂ab : s₂ ∈ Icc a b := ⟨hs.1.trans hs₂C.2.1, hs₂C.2.2⟩
    have hleft : ∀ u ∈ Ioo s s₂, u ∉ T := fun u hu huT =>
      (not_le.mpr hu.2) (hge u ⟨huT, hu.1.le, hu.2.le.trans hs₂C.2.2⟩)
    have hmid : ∀ ε > 0, (max s (s₂ - ε) + s₂) / 2 ∈ Ioo s s₂ ∧
        (max s (s₂ - ε) + s₂) / 2 ∈ Ioo (s₂ - ε) (s₂ + ε) := by
      intro ε hε
      have h1 := le_max_left s (s₂ - ε)
      have h2 := le_max_right s (s₂ - ε)
      have h3 : max s (s₂ - ε) < s₂ := max_lt hss₂ (by linarith)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨δ, hδ, hδT, -⟩ := htrans s₂ hs₂ab hs₂C.1 (fun ε hε =>
      ⟨_, (hmid ε hε).2, hleft _ (hmid ε hε).1⟩)
    have hu := hmid δ hδ
    exact hleft _ hu.1 (hδT _ ⟨hu.2.1, hu.1.2⟩)
  have hiff : ∀ s ∈ Icc a b, s ∈ T ↔ s ≤ h := fun s hs =>
    ⟨fun hsT => hle s ⟨hsT, hs⟩, fun hsh => hfill s ⟨hs.1, hsh⟩⟩
  refine ⟨h, ⟨hah, hhb⟩, hiff, fun s hs => ⟨fun ⟨hsT, hsb⟩ => ?_, fun hsh => hsh ▸ ⟨hhC.1, hbdry⟩⟩⟩
  have hsh : s ≤ h := (hiff s hs).1 hsT
  by_contra hne
  have hslt : s < h := lt_of_le_of_ne hsh hne
  obtain ⟨δ, hδ, -, hδout⟩ := htrans s hs hsT hsb
  have hu : min (s + δ / 2) h ∈ Ioo s (s + δ) := by
    constructor
    · rcases min_choice (s + δ / 2) h with hm | hm <;> rw [hm] <;> linarith
    · exact (min_le_left _ _).trans_lt (by linarith)
  have hmin_le_h : min (s + δ / 2) h ≤ h := min_le_right _ _
  have hmin_ge_a : a ≤ min (s + δ / 2) h := by linarith [hu.1, hs.1]
  have hmin_le_b : min (s + δ / 2) h ≤ b := hmin_le_h.trans hhb.le
  exact hδout _ hu ((hiff _ ⟨hmin_ge_a, hmin_le_b⟩).2 hmin_le_h)

end DifferentialGeometry.Topology
