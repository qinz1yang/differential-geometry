module

public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace Metric

theorem exists_mem_eq_edist_of_ball_diff_subset
    {X : Type*} [TopologicalSpace X] [EDist X]
    (hself : ∀ x : X, edist x x = 0)
    (hcont : ∀ x : X, Continuous (fun y : X => edist x y))
    {S V W : Set X} (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    {x q : X} {a b c : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hpath : ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = q ∧
      ∀ t ∈ Icc 0 1, edist (γ t) x < ENNReal.ofReal c)
    (hS : ∀ z ∈ S, edist x z ≤ ENNReal.ofReal b)
    (hcover : eball x (ENNReal.ofReal c) \ S ⊆ V ∪ W) (hq : q ∈ V)
    (ha : ENNReal.ofReal a ≤ edist x q) :
    ∃ q' ∈ V, edist x q' = ENNReal.ofReal a := by
  have ha0 : 0 < a := hb.trans_lt hba
  obtain ⟨γ, hγ, hγ0, hγ1, hγball⟩ := hpath
  let φ : ℝ → ℝ≥0∞ := fun s => edist x (γ s)
  have hφ : ContinuousOn φ (Icc 0 1) := (hcont x).comp_continuousOn hγ
  let T : Set ℝ := Icc 0 1 ∩ φ ⁻¹' Iic (ENNReal.ofReal a)
  have hTc : IsClosed T := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hT0 : (0 : ℝ) ∈ T :=
    ⟨⟨le_rfl, zero_le_one⟩, by
      change edist x (γ 0) ≤ ENNReal.ofReal a
      rw [hγ0, hself]
      exact bot_le⟩
  have hTb : BddAbove T := ⟨1, fun s hs => hs.1.2⟩
  set s0 := sSup T with hs0
  have hs0T : s0 ∈ T := hTc.csSup_mem ⟨0, hT0⟩ hTb
  have hs0I : s0 ∈ Icc (0 : ℝ) 1 := hs0T.1
  have hgt : ∀ s ∈ Ioc s0 1, ENNReal.ofReal a < φ s := by
    intro s hs
    by_contra hle
    exact absurd (le_csSup hTb ⟨⟨hs0I.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
      (not_le.mpr hs.1)
  have hφs0 : φ s0 = ENNReal.ofReal a := by
    refine le_antisymm hs0T.2 ?_
    rcases hs0I.2.eq_or_lt with h1 | h1
    · change ENNReal.ofReal a ≤ edist x (γ s0)
      rw [h1, hγ1]
      exact ha
    · have htend : Tendsto φ (𝓝[>] s0) (𝓝 (φ s0)) :=
        ((hφ s0 hs0I).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, h1, fun s (hs : s ∈ Iio 1 ∩ Ioi s0) =>
            ⟨hs0I.1.trans hs.2.le, hs.1.le⟩⟩)).tendsto
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT h1] with s hs
      exact (hgt s ⟨hs.1, hs.2.le⟩).le
  have hge : ∀ s ∈ Icc s0 1, ENNReal.ofReal a ≤ φ s := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hφs0]
    · exact (hgt s ⟨h, hs.2⟩).le
  have hpre : IsPreconnected (γ '' Icc s0 1) :=
    isPreconnected_Icc.image γ (hγ.mono (Icc_subset_Icc hs0I.1 le_rfl))
  have hZ : γ '' Icc s0 1 ⊆ V ∪ W := by
    rintro _ ⟨s, hs, rfl⟩
    refine hcover ⟨hγball s ⟨hs0I.1.trans hs.1, hs.2⟩, fun hsS => ?_⟩
    have h3 : ENNReal.ofReal b < ENNReal.ofReal a :=
      (ENNReal.ofReal_lt_ofReal_iff ha0).mpr hba
    exact absurd ((hge s hs).trans (hS _ hsS)) (not_le.mpr h3)
  have hqZ : q ∈ γ '' Icc s0 1 := ⟨1, ⟨hs0I.2, le_rfl⟩, hγ1⟩
  rcases hpre.subset_or_subset hV hW hVW hZ with hZV | hZW
  · exact ⟨γ s0, hZV ⟨s0, ⟨le_rfl, hs0I.2⟩, rfl⟩, hφs0⟩
  · exact absurd (hZW hqZ) (disjoint_left.mp hVW hq)

end Metric
