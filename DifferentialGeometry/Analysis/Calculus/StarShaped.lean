module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter
open scoped Topology

theorem starShaped_ray_eq_Ioo_or_Ioi {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] {A : Set V}
    (h0 : A ∈ 𝓝 0)
    (hdown : ∀ a ∈ A, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • a ∈ A)
    (hext : ∀ a ∈ A, ∃ s : ℝ, 1 < s ∧ s • a ∈ A) (u : V) :
    (∃ b : ℝ, 0 < b ∧ {t : ℝ | 0 < t ∧ t • u ∈ A} = Ioo 0 b) ∨
      {t : ℝ | 0 < t ∧ t • u ∈ A} = Ioi 0 := by
  classical
  by_cases hu : u = 0
  · subst u
    right
    have h0A : (0 : V) ∈ A := mem_of_mem_nhds h0
    ext t
    simp only [mem_ofPred_eq, mem_Ioi, smul_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, h0A⟩⟩
  let S : Set ℝ := {t : ℝ | 0 < t ∧ t • u ∈ A}
  have hcont : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    have hu : Tendsto (fun _ : ℝ => u) (𝓝 0) (𝓝 u) := tendsto_const_nhds
    simpa using ht.smul hu
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t • u ∈ A :=
    eventually_nhdsWithin_of_eventually_nhds (hcont.eventually h0)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hSne : S.Nonempty := by
    obtain ⟨t, ht⟩ := (hmem.and hpos).exists
    exact ⟨t, ht.2, ht.1⟩
  have hdownS : ∀ {s t : ℝ}, 0 < s → s ≤ t → t ∈ S → s ∈ S := by
    intro s t hs hst ht
    refine ⟨hs, ?_⟩
    have hcoef0 : 0 ≤ s / t := div_nonneg hs.le ht.1.le
    have hcoef1 : s / t ≤ 1 := (div_le_one ht.1).mpr hst
    have h := hdown (t • u) ht.2 (s / t) hcoef0 hcoef1
    simpa only [smul_smul, div_mul_cancel₀ s ht.1.ne'] using h
  have hextS : ∀ {t : ℝ}, t ∈ S → ∃ s : ℝ, s ∈ S ∧ t < s := by
    intro t ht
    obtain ⟨q, hq, hqA⟩ := hext (t • u) ht.2
    refine ⟨q * t, ⟨mul_pos (zero_lt_one.trans hq) ht.1, ?_⟩, ?_⟩
    · simpa only [smul_smul] using hqA
    · nlinarith [mul_pos (sub_pos.mpr hq) ht.1]
  by_cases hbdd : BddAbove S
  · left
    obtain ⟨a, ha⟩ := hSne
    refine ⟨sSup S, ?_, ?_⟩
    · exact lt_of_lt_of_le ha.1 (le_csSup hbdd ha)
    · ext t
      simp only [mem_ofPred_eq, mem_Ioo]
      constructor
      · intro ht
        have htle : t ≤ sSup S := le_csSup hbdd ht
        have htne : t ≠ sSup S := by
          intro heq
          obtain ⟨s, hs, hts⟩ := hextS ht
          have hsle : s ≤ sSup S := le_csSup hbdd hs
          linarith
        exact ⟨ht.1, lt_of_le_of_ne htle htne⟩
      · intro ht
        obtain ⟨s, hs, hts⟩ := (lt_csSup_iff hbdd ⟨a, ha⟩).mp ht.2
        exact hdownS ht.1 hts.le hs
  · right
    ext t
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor
    · exact fun ht => ht.1
    · intro ht
      obtain ⟨s, hs, hts⟩ := (not_bddAbove_iff.mp hbdd) t
      exact hdownS ht hts.le hs

