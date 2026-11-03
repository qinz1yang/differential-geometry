module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace DifferentialGeometry.Analysis

open Set

theorem exists_excursion_interval {h : ℝ → ℝ} {a b t R : ℝ}
    (hh : ContinuousOn h (Icc a b)) (ht : t ∈ Icc a b)
    (ha : h a = 0) (hb : h b = 0) (hR : 0 < R) (hRt : R < h t) :
    ∃ u v, u ∈ Icc a t ∧ v ∈ Icc t b ∧ h u = R ∧ h v = R ∧
      ∀ s ∈ Icc u v, R ≤ h s := by
  have hleft : ContinuousOn h (Icc a t) :=
    hh.mono (Icc_subset_Icc le_rfl ht.2)
  have hright : ContinuousOn h (Icc t b) :=
    hh.mono (Icc_subset_Icc ht.1 le_rfl)
  have hnleft : (Icc a t ∩ h ⁻¹' {R}).Nonempty := by
    obtain ⟨u, hu, heq⟩ := intermediate_value_Icc ht.1 hleft
      (show R ∈ Icc (h a) (h t) by rw [ha]; exact ⟨hR.le, hRt.le⟩)
    exact ⟨u, hu, heq⟩
  have hnright : (Icc t b ∩ h ⁻¹' {R}).Nonempty := by
    obtain ⟨v, hv, heq⟩ := intermediate_value_Icc' ht.2 hright
      (show R ∈ Icc (h b) (h t) by rw [hb]; exact ⟨hR.le, hRt.le⟩)
    exact ⟨v, hv, heq⟩
  have hcleft : IsCompact (Icc a t ∩ h ⁻¹' {R}) :=
    isCompact_Icc.of_isClosed_subset
      (hleft.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hcright : IsCompact (Icc t b ∩ h ⁻¹' {R}) :=
    isCompact_Icc.of_isClosed_subset
      (hright.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u, hu⟩ := hcleft.exists_isGreatest hnleft
  obtain ⟨v, hv⟩ := hcright.exists_isLeast hnright
  have huR : h u = R := hu.1.2
  have hvR : h v = R := hv.1.2
  refine ⟨u, v, hu.1.1, hv.1.1, huR, hvR, ?_⟩
  intro s hs
  by_contra hnot
  have hsR : h s < R := lt_of_not_ge hnot
  rcases le_total s t with hst | hts
  · have hc : ContinuousOn h (Icc s t) :=
      hh.mono (Icc_subset_Icc (hu.1.1.1.trans hs.1) ht.2)
    obtain ⟨w, hw, hwR⟩ := intermediate_value_Icc hst hc ⟨hsR.le, hRt.le⟩
    have hwu : w ≤ u := hu.2 ⟨⟨(hu.1.1.1.trans hs.1).trans hw.1, hw.2⟩, hwR⟩
    have hsu : s = u := le_antisymm (hw.1.trans hwu) hs.1
    rw [hsu, huR] at hsR
    exact (lt_irrefl R) hsR
  · have hc : ContinuousOn h (Icc t s) :=
      hh.mono (Icc_subset_Icc ht.1 (hs.2.trans hv.1.1.2))
    obtain ⟨w, hw, hwR⟩ := intermediate_value_Icc' hts hc ⟨hsR.le, hRt.le⟩
    have hvw : v ≤ w := hv.2 ⟨⟨hw.1, hw.2.trans (hs.2.trans hv.1.1.2)⟩, hwR⟩
    have hsv : s = v := le_antisymm hs.2 (hvw.trans hw.2)
    rw [hsv, hvR] at hsR
    exact (lt_irrefl R) hsR

theorem existsUnique_nonneg_eq_zero_of_continuousOn_strictMono {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hmono : StrictMonoOn f (Ici 0))
    (h0 : f 0 ≤ 0) (hU : ∃ U, 0 < U ∧ 0 < f U) :
    ∃! u : ℝ, 0 ≤ u ∧ f u = 0 := by
  obtain ⟨U, hUpos, hUf⟩ := hU
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hUpos.le
    (hf.mono (Icc_subset_Ici_self)) (show 0 ∈ Icc (f 0) (f U) from ⟨h0, hUf.le⟩)
  refine ⟨u, ⟨hu.1, hfu⟩, ?_⟩
  intro v hv
  exact hmono.injOn hv.1 hu.1 (hv.2.trans hfu.symm)

end DifferentialGeometry.Analysis
