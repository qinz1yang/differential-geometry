module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Set Filter
open scoped Topology

theorem StrictAnti.mem_Ioo_of_tendsto {g : ℝ → ℝ} (hanti : StrictAnti g)
    {a b : ℝ} (hbot : Tendsto g atBot (𝓝 a)) (htop : Tendsto g atTop (𝓝 b)) (t : ℝ) :
    g t ∈ Ioo b a := by
  constructor
  · have hle : b ≤ g t := by
      refine le_of_tendsto htop ?_
      exact eventually_atTop.mpr ⟨t, fun s hs => hanti.antitone hs⟩
    refine lt_of_le_of_ne hle ?_
    intro heq
    obtain ⟨s, hts⟩ := exists_gt t
    have hgs : g s < b := by simpa [heq] using hanti hts
    have hb_le : b ≤ g s := by
      refine le_of_tendsto htop ?_
      exact eventually_atTop.mpr ⟨s, fun u hu => hanti.antitone hu⟩
    exact (not_lt_of_ge hb_le) hgs
  · have hle : g t ≤ a := by
      refine ge_of_tendsto hbot ?_
      exact eventually_atBot.mpr ⟨t, fun s hs => hanti.antitone hs⟩
    refine lt_of_le_of_ne hle ?_
    intro heq
    obtain ⟨s, hst⟩ := exists_lt t
    have hgs : a < g s := by simpa [heq] using hanti hst
    have hgs_le : g s ≤ a := by
      refine ge_of_tendsto hbot ?_
      exact eventually_atBot.mpr ⟨s, fun u hu => hanti.antitone hu⟩
    exact (not_lt_of_ge hgs_le) hgs

theorem StrictAnti.existsUnique_eq_of_tendsto {g : ℝ → ℝ} (hanti : StrictAnti g)
    (hcont : Continuous g) {a b : ℝ} (hbot : Tendsto g atBot (𝓝 a))
    (htop : Tendsto g atTop (𝓝 b)) {c : ℝ} (hc : c ∈ Ioo b a) :
    ∃! t, g t = c := by
  have hlow : ∀ᶠ t in atTop, g t ≤ c := htop.eventually (Iic_mem_nhds hc.1)
  have hhigh : ∀ᶠ t in atBot, c ≤ g t := hbot.eventually (Ici_mem_nhds hc.2)
  obtain ⟨t, ht⟩ := intermediate_value_univ₂_eventually₂ hcont continuous_const hlow hhigh
  exact ⟨t, ht, fun s hs => hanti.injective (hs.trans ht.symm)⟩
