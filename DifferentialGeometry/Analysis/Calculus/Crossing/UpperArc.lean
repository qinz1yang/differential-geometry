module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_upperArc_Icc {g : ℝ → ℝ} (hg : Continuous g)
    (htr : ∀ t, (∃ k : ℤ, g t = k) → deriv g t ≠ 0)
    {j : ℤ} (h0 : g 0 < j) (h1 : g 1 < j) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1)
    (hj : (j : ℝ) ≤ g t₁) :
    ∃ a b, 0 < a ∧ b < 1 ∧ a < b ∧ g b = g a ∧
      (∃ k : ℤ, g a = k) ∧
      ∀ t ∈ Ioo a b, g a < g t ∧ g t < g a + 1 := by
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr
    (show (0 : ℝ) ≤ 1 by norm_num)) hg.continuousOn
  set M := g tm with hM
  have hMj : (j : ℝ) ≤ M := hj.trans (hmax ht₁)
  set K : ℤ := ⌊M⌋ with hKdef
  have hKle : (K : ℝ) ≤ M := Int.floor_le _
  have hKlt : M < K + 1 := Int.lt_floor_add_one _
  have hjK : j ≤ K := Int.le_floor.mpr hMj
  have hjK' : (j : ℝ) ≤ K := by exact_mod_cast hjK
  have htm0 : 0 < tm := by
    rcases eq_or_lt_of_le htm.1 with he | hlt
    · rw [hM, ← he] at hMj; linarith
    · exact hlt
  have htm1 : tm < 1 := by
    rcases eq_or_lt_of_le htm.2 with he | hlt
    · rw [hM, he] at hMj; linarith
    · exact hlt
  have hMK : (K : ℝ) < M := by
    refine lt_of_le_of_ne hKle fun he => ?_
    have hloc : IsLocalMax g tm := by
      filter_upwards [Ioo_mem_nhds htm0 htm1] with u hu
      exact hmax ⟨hu.1.le, hu.2.le⟩
    exact htr tm ⟨K, he.symm⟩ hloc.deriv_eq_zero
  set Z₁ := {t | t ∈ Icc 0 tm ∧ g t = K} with hZ₁
  have hZ₁c : IsCompact Z₁ :=
    isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  have hZ₁n : Z₁.Nonempty := by
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc htm.1 hg.continuousOn
      ⟨by linarith, hKle⟩
    exact ⟨u, hu, hu'⟩
  set Z₂ := {t | t ∈ Icc tm 1 ∧ g t = K} with hZ₂
  have hZ₂c : IsCompact Z₂ :=
    isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  have hZ₂n : Z₂.Nonempty := by
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' htm.2 hg.continuousOn
      ⟨by linarith, hKle⟩
    exact ⟨u, hu, hu'⟩
  set a := sSup Z₁
  set b := sInf Z₂
  have ha : a ∈ Z₁ := hZ₁c.sSup_mem hZ₁n
  have hb : b ∈ Z₂ := hZ₂c.sInf_mem hZ₂n
  have hatm : a < tm := lt_of_le_of_ne ha.1.2 fun he => by
    have := ha.2; rw [he] at this; linarith
  have hbtm : tm < b := lt_of_le_of_ne hb.1.1 fun he => by
    have := hb.2; rw [← he] at this; linarith
  have hleft : ∀ t ∈ Ioc a tm, (K : ℝ) < g t := by
    intro t ht
    by_contra hn
    push Not at hn
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc ht.2 hg.continuousOn ⟨hn, hKle⟩
    have : u ≤ a := le_csSup hZ₁c.bddAbove ⟨⟨by linarith [ha.1.1, ht.1, hu.1], hu.2⟩, hu'⟩
    linarith [ht.1, hu.1]
  have hright : ∀ t ∈ Ico tm b, (K : ℝ) < g t := by
    intro t ht
    by_contra hn
    push Not at hn
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' ht.1 hg.continuousOn ⟨hn, hKle⟩
    have : b ≤ u := csInf_le hZ₂c.bddBelow ⟨⟨hu.1, by linarith [hb.1.2, ht.2, hu.2]⟩, hu'⟩
    linarith [ht.2, hu.2]
  have ha0 : 0 < a := lt_of_le_of_ne ha.1.1 fun he => by
    have := ha.2; rw [← he] at this; linarith
  have hb1 : b < 1 := lt_of_le_of_ne hb.1.2 fun he => by
    have := hb.2; rw [he] at this; linarith
  refine ⟨a, b, ha0, hb1, hatm.trans hbtm, ?_, ⟨K, ha.2⟩, ?_⟩
  · rw [ha.2, hb.2]
  · intro t ht
    rw [ha.2]
    refine ⟨?_, lt_of_le_of_lt (hmax ⟨by linarith [ha0, ht.1],
      by linarith [hb1, ht.2]⟩) hKlt⟩
    rcases le_total t tm with hle | hle
    · exact hleft t ⟨ht.1, hle⟩
    · exact hright t ⟨hle, ht.2⟩

end DifferentialGeometry.Analysis
