module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_first_zero_of_compact_time {P : Type*} [TopologicalSpace P]
    {time : P → ℝ} (htime : Continuous time) {phi : P → ℝ} (hphi : Continuous phi)
    (hP : IsCompact (univ : Set P))
    {t0 delta : ℝ}
    (h0 : ∀ p, time p = t0 → 0 < phi p)
    (hneg : ∃ p, time p ∈ Icc t0 (t0 + delta) ∧ phi p < 0)
    (hbelow : ∀ p, time p ∈ Ioc t0 (t0 + delta) → phi p < 0 →
      ∀ᶠ s in 𝓝[<] (time p), s ∈ Icc t0 (t0 + delta) ∧
        ∃ q, time q = s ∧ phi q < 0) :
    ∃ p, time p ∈ Ioc t0 (t0 + delta) ∧ phi p = 0 ∧
      ∀ q, time q ∈ Icc t0 (time p) → 0 ≤ phi q := by
  let Z : Set P := {p | time p ∈ Icc t0 (t0 + delta) ∧ phi p ≤ 0}
  have hZclosed : IsClosed Z :=
    (isClosed_Icc.preimage htime).inter (isClosed_Iic.preimage hphi)
  have hZcompact : IsCompact Z :=
    hP.of_isClosed_subset hZclosed (subset_univ _)
  obtain ⟨pbad, hbad⟩ := hneg
  have hZne : Z.Nonempty := ⟨pbad, hbad.1, hbad.2.le⟩
  obtain ⟨p, hpZ, hmin⟩ := hZcompact.exists_isMinOn hZne htime.continuousOn
  have ht_mem : time p ∈ Icc t0 (t0 + delta) := hpZ.1
  have ht_gt : t0 < time p := by
    refine lt_of_le_of_ne ht_mem.1 ?_
    intro ht
    exact (not_lt_of_ge hpZ.2) (h0 p ht.symm)
  have hphi_eq : phi p = 0 := by
    refine le_antisymm hpZ.2 ?_
    by_contra hnot
    have hnegp : phi p < 0 := lt_of_not_ge hnot
    obtain ⟨s, ⟨hs, q, hqtime, hqneg⟩, hst⟩ :=
      ((hbelow p ⟨ht_gt, ht_mem.2⟩ hnegp).and self_mem_nhdsWithin).exists
    have hqZ : q ∈ Z := ⟨by rwa [hqtime], hqneg.le⟩
    have hle : time p ≤ time q := hmin hqZ
    linarith
  refine ⟨p, ⟨ht_gt, ht_mem.2⟩, hphi_eq, ?_⟩
  intro q hq
  by_contra hnot
  have hqneg : phi q < 0 := lt_of_not_ge hnot
  have hqZ : q ∈ Z := ⟨⟨hq.1, hq.2.trans ht_mem.2⟩, hqneg.le⟩
  have hle : time p ≤ time q := hmin hqZ
  have hqe : time q = time p := le_antisymm hq.2 hle
  have hqIoc : time q ∈ Ioc t0 (t0 + delta) := by
    rw [hqe]
    exact ⟨ht_gt, ht_mem.2⟩
  obtain ⟨s, ⟨hs, r, hr_time, hr_neg⟩, hst⟩ :=
    ((hbelow q hqIoc hqneg).and self_mem_nhdsWithin).exists
  have hrZ : r ∈ Z := ⟨by rwa [hr_time], hr_neg.le⟩
  have hle' : time p ≤ time r := hmin hrZ
  linarith

theorem exists_first_zero_on_compact_slab {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {phi : ℝ × M → ℝ} (hphi : Continuous phi) {t0 delta : ℝ} (_hdelta : 0 < delta)
    (h0 : ∀ x, 0 < phi (t0, x))
    (hneg : ∃ t x, t ∈ Icc t0 (t0 + delta) ∧ phi (t, x) < 0) :
    ∃ t x, t ∈ Ioc t0 (t0 + delta) ∧ phi (t, x) = 0 ∧
      ∀ s, s ∈ Icc t0 t → ∀ y, 0 ≤ phi (s, y) := by
  let P := {p : ℝ × M // p.1 ∈ Icc t0 (t0 + delta)}
  have hP : IsCompact {p : ℝ × M | p.1 ∈ Icc t0 (t0 + delta)} :=
    (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))).of_isClosed_subset
      (isClosed_Icc.preimage continuous_fst) (fun p hp => ⟨hp, mem_univ p.2⟩)
  let time : P → ℝ := fun p => p.1.1
  let psi : P → ℝ := fun p => phi p.1
  have htime : Continuous time := continuous_fst.comp continuous_subtype_val
  have hpsi : Continuous psi := hphi.comp continuous_subtype_val
  have h0' : ∀ p : P, time p = t0 → 0 < psi p := by
    rintro ⟨⟨t, x⟩, ht⟩ ht0
    have ht' : t = t0 := by simpa [time] using ht0
    simpa [psi, ht'] using h0 x
  have hneg' : ∃ p : P, time p ∈ Icc t0 (t0 + delta) ∧ psi p < 0 := by
    obtain ⟨t, x, ht, hnegx⟩ := hneg
    exact ⟨⟨(t, x), ht⟩, ht, hnegx⟩
  have hbelow' : ∀ p : P, time p ∈ Ioc t0 (t0 + delta) → psi p < 0 →
      ∀ᶠ s in 𝓝[<] (time p), s ∈ Icc t0 (t0 + delta) ∧
        ∃ q, time q = s ∧ psi q < 0 := by
    rintro ⟨⟨t, x⟩, htI⟩ htIoc hnegp
    have hcontAt : ContinuousAt phi (t, x) := hphi.continuousAt
    have hpre : {z : ℝ × M | phi z < 0} ∈ 𝓝 (t, x) :=
      hcontAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hnegp)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hpre
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    have hxV : x ∈ V := mem_of_mem_nhds hV
    have hlt : max t0 l < t := max_lt htIoc.1 hlr.1
    have hUevent : Ioo (max t0 l) r ∈ 𝓝 t := Ioo_mem_nhds hlt hlr.2
    filter_upwards [nhdsWithin_le_nhds hUevent, self_mem_nhdsWithin] with s hs hst
    have hsI : s ∈ Icc t0 (t0 + delta) :=
      ⟨(le_max_left t0 l).trans hs.1.le, hst.le.trans htIoc.2⟩
    refine ⟨hsI, ?_⟩
    refine ⟨⟨(s, x), hsI⟩, rfl, ?_⟩
    have hls : l < s := (le_max_right t0 l).trans_lt hs.1
    exact hUV ⟨hsub ⟨hls, hst.trans hlr.2⟩, hxV⟩
  obtain ⟨p, hpt, hpeq, hnonneg⟩ :=
    exists_first_zero_of_compact_time htime hpsi (isCompact_iff_isCompact_univ.mp hP) h0' hneg' hbelow'
  refine ⟨time p, p.1.2, hpt, hpeq, ?_⟩
  intro s hs y
  exact hnonneg ⟨(s, y), ⟨hs.1, hs.2.trans p.2.2⟩⟩ ⟨hs.1, hs.2⟩

end DifferentialGeometry.Topology
