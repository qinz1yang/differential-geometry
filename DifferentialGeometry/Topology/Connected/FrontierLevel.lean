module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.Connected.Frontier

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology

private theorem isPreconnected_image_of_ordConnected {Y X : Type*} [TopologicalSpace Y]
    [ConnectedSpace Y] [TopologicalSpace X] {J I : Set ℝ} (hJ : IsPreconnected J)
    (hI : OrdConnected I) {f : Y × J → X} (hf : Continuous f) :
    IsPreconnected (f '' {p : Y × J | (p.2 : ℝ) ∈ I}) := by
  have hg : IsEmbedding (fun p : Y × J => (p.1, (p.2 : ℝ))) :=
    IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have himage : (fun p : Y × J => (p.1, (p.2 : ℝ))) '' {p : Y × J | (p.2 : ℝ) ∈ I} =
      univ ×ˢ (J ∩ I) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_univ _, q.2.2, hq⟩
    · rintro ⟨-, hpJ, hpI⟩
      exact ⟨(p.1, ⟨p.2, hpJ⟩), hpI, rfl⟩
  have hpre : IsPreconnected {p : Y × J | (p.2 : ℝ) ∈ I} := by
    rw [← hg.isInducing.isPreconnected_image, himage]
    exact isPreconnected_univ.prod ((hJ.ordConnected.inter hI).isPreconnected)
  exact hpre.image f hf.continuousOn

private theorem exists_lt_mem_of_mem_interior {J : Set ℝ} {t : ℝ} (ht : t ∈ interior J) :
    ∃ s ∈ J, s < t := by
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨s, hls, hst⟩ := exists_between hlu.1
  exact ⟨s, hsub ⟨hls, hst.trans hlu.2⟩, hst⟩

private theorem exists_gt_mem_of_mem_interior {J : Set ℝ} {t : ℝ} (ht : t ∈ interior J) :
    ∃ s ∈ J, t < s := by
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨s, hts, hsu⟩ := exists_between hlu.2
  exact ⟨s, hsub ⟨hlu.1.trans hts, hsu⟩, hts⟩

theorem frontier_eq_level_sides
    {Y X : Type*} [TopologicalSpace Y] [ConnectedSpace Y] [TopologicalSpace X]
    {J : Set ℝ} (hJ : IsPreconnected J) {t : ℝ} (_ht : t ∈ interior J)
    {f : Y × J → X} (hf : Continuous f) {D : Set X} (hD : IsClosed D)
    (hfront : ∀ p, f p ∈ frontier D ↔ (p.2 : ℝ) = t)
    (hin : ∃ p, f p ∈ interior D) (hout : ∃ p, f p ∉ D) :
    ((∀ p, f p ∈ interior D ↔ (p.2 : ℝ) < t) ∧
      (∀ p, f p ∈ D ↔ (p.2 : ℝ) ≤ t)) ∨
    ((∀ p, f p ∈ interior D ↔ t < (p.2 : ℝ)) ∧
      ∀ p, f p ∈ D ↔ t ≤ (p.2 : ℝ)) := by
  let L := f '' {p : Y × J | (p.2 : ℝ) < t}
  let R := f '' {p : Y × J | t < (p.2 : ℝ)}
  have hL : IsPreconnected L :=
    isPreconnected_image_of_ordConnected hJ ordConnected_Iio hf
  have hR : IsPreconnected R :=
    isPreconnected_image_of_ordConnected hJ ordConnected_Ioi hf
  have hLf : Disjoint L (frontier D) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ hpf
    exact hp.ne ((hfront p).mp hpf)
  have hRf : Disjoint R (frontier D) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ hpf
    exact hp.ne' ((hfront p).mp hpf)
  have hside (B : Set X) (hB : IsPreconnected B) (hBf : Disjoint B (frontier D)) :
      B ⊆ interior D ∨ B ⊆ Dᶜ := by
    by_cases hmeet : (B ∩ interior D).Nonempty
    · exact Or.inl (subset_interior_of_isPreconnected_of_disjoint_frontier hB hBf hmeet)
    · right
      intro x hxB hxD
      apply disjoint_left.mp hBf hxB
      rw [hD.frontier_eq]
      exact ⟨hxD, fun hxI => hmeet ⟨x, hxB, hxI⟩⟩
  have hlower (hLI : L ⊆ interior D) (hRO : R ⊆ Dᶜ) (p : Y × J) :
      (f p ∈ interior D ↔ (p.2 : ℝ) < t) ∧ (f p ∈ D ↔ (p.2 : ℝ) ≤ t) := by
    rcases lt_trichotomy (p.2 : ℝ) t with hp | hp | hp
    · have hi := hLI ⟨p, hp, rfl⟩
      exact ⟨iff_of_true hi hp, iff_of_true (interior_subset hi) hp.le⟩
    · have hb := (hfront p).mpr hp
      exact ⟨iff_of_false hb.2 (not_lt.mpr hp.ge),
        iff_of_true (hD.frontier_subset hb) hp.le⟩
    · have ho := hRO ⟨p, hp, rfl⟩
      exact ⟨iff_of_false (fun hi => ho (interior_subset hi)) (not_lt.mpr hp.le),
        iff_of_false ho (not_le.mpr hp)⟩
  have hupper (hLO : L ⊆ Dᶜ) (hRI : R ⊆ interior D) (p : Y × J) :
      (f p ∈ interior D ↔ t < (p.2 : ℝ)) ∧ (f p ∈ D ↔ t ≤ (p.2 : ℝ)) := by
    rcases lt_trichotomy (p.2 : ℝ) t with hp | hp | hp
    · have ho := hLO ⟨p, hp, rfl⟩
      exact ⟨iff_of_false (fun hi => ho (interior_subset hi)) (not_lt.mpr hp.le),
        iff_of_false ho (not_le.mpr hp)⟩
    · have hb := (hfront p).mpr hp
      exact ⟨iff_of_false hb.2 (not_lt.mpr hp.le),
        iff_of_true (hD.frontier_subset hb) hp.ge⟩
    · have hi := hRI ⟨p, hp, rfl⟩
      exact ⟨iff_of_true hi hp, iff_of_true (interior_subset hi) hp.le⟩
  rcases hside L hL hLf with hLI | hLO <;>
    rcases hside R hR hRf with hRI | hRO
  · obtain ⟨p, hp⟩ := hout
    apply False.elim
    apply hp
    rcases lt_trichotomy (p.2 : ℝ) t with hl | he | hr
    · exact interior_subset (hLI ⟨p, hl, rfl⟩)
    · exact hD.frontier_subset ((hfront p).mpr he)
    · exact interior_subset (hRI ⟨p, hr, rfl⟩)
  · exact Or.inl ⟨fun p => (hlower hLI hRO p).1, fun p => (hlower hLI hRO p).2⟩
  · exact Or.inr ⟨fun p => (hupper hLO hRI p).1, fun p => (hupper hLO hRI p).2⟩
  · obtain ⟨p, hp⟩ := hin
    apply False.elim
    rcases lt_trichotomy (p.2 : ℝ) t with hl | he | hr
    · exact hLO ⟨p, hl, rfl⟩ (interior_subset hp)
    · exact ((hfront p).mpr he).2 hp
    · exact hRO ⟨p, hr, rfl⟩ (interior_subset hp)

theorem isConnected_inter_and_sdiff_of_frontier_level
    {Y X : Type*} [TopologicalSpace Y] [ConnectedSpace Y] [TopologicalSpace X]
    {J : Set ℝ} (hJ : IsPreconnected J) {t : ℝ} (ht : t ∈ interior J)
    {f : Y × J → X} (hf : Continuous f) {D : Set X} (hD : IsClosed D)
    (hfront : ∀ p, f p ∈ frontier D ↔ (p.2 : ℝ) = t)
    (hin : ∃ p, f p ∈ interior D) (hout : ∃ p, f p ∉ D) :
    IsConnected (range f ∩ D) ∧ IsConnected (range f \ D) := by
  have he (Q : Set X) (I : Set ℝ) (hQI : ∀ p, f p ∈ Q ↔ (p.2 : ℝ) ∈ I) :
      range f ∩ Q = f '' {p | (p.2 : ℝ) ∈ I} := by
    apply Subset.antisymm
    · rintro x ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (hQI p).mp hp, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, (hQI p).mpr hp⟩
  rcases frontier_eq_level_sides hJ ht hf hD hfront hin hout with ⟨-, hDD⟩ | ⟨-, hDD⟩
  · have hDI (p : Y × J) : f p ∈ D ↔ (p.2 : ℝ) ∈ Iic t := by
      rw [hDD p, mem_Iic]
    have hDO (p : Y × J) : f p ∈ Dᶜ ↔ (p.2 : ℝ) ∈ Ioi t := by
      rw [mem_compl_iff, hDD p, mem_Ioi]
      exact not_le
    change IsConnected (range f ∩ D) ∧ IsConnected (range f ∩ Dᶜ)
    rw [he D _ hDI, he Dᶜ _ hDO]
    have hle : IsConnected (f '' {p : Y × J | (p.2 : ℝ) ∈ Iic t}) := by
      obtain ⟨s, hsJ, hst⟩ := exists_lt_mem_of_mem_interior ht
      let y : Y × J := (Classical.choice (inferInstance : Nonempty Y), ⟨s, hsJ⟩)
      refine ⟨⟨f y, mem_image_of_mem f (mem_Iic.mpr hst.le)⟩,
        isPreconnected_image_of_ordConnected hJ ordConnected_Iic hf⟩
    have hgt : IsConnected (f '' {p : Y × J | (p.2 : ℝ) ∈ Ioi t}) := by
      obtain ⟨s, hsJ, hts⟩ := exists_gt_mem_of_mem_interior ht
      let y : Y × J := (Classical.choice (inferInstance : Nonempty Y), ⟨s, hsJ⟩)
      refine ⟨⟨f y, mem_image_of_mem f (mem_Ioi.mpr hts)⟩,
        isPreconnected_image_of_ordConnected hJ ordConnected_Ioi hf⟩
    exact ⟨hle, hgt⟩
  · have hDI (p : Y × J) : f p ∈ D ↔ (p.2 : ℝ) ∈ Ici t := by
      rw [hDD p, mem_Ici]
    have hDO (p : Y × J) : f p ∈ Dᶜ ↔ (p.2 : ℝ) ∈ Iio t := by
      rw [mem_compl_iff, hDD p, mem_Iio]
      exact not_le
    change IsConnected (range f ∩ D) ∧ IsConnected (range f ∩ Dᶜ)
    rw [he D _ hDI, he Dᶜ _ hDO]
    have hge : IsConnected (f '' {p : Y × J | (p.2 : ℝ) ∈ Ici t}) := by
      obtain ⟨s, hsJ, hts⟩ := exists_gt_mem_of_mem_interior ht
      let y : Y × J := (Classical.choice (inferInstance : Nonempty Y), ⟨s, hsJ⟩)
      refine ⟨⟨f y, mem_image_of_mem f (mem_Ici.mpr hts.le)⟩,
        isPreconnected_image_of_ordConnected hJ ordConnected_Ici hf⟩
    have hlt : IsConnected (f '' {p : Y × J | (p.2 : ℝ) ∈ Iio t}) := by
      obtain ⟨s, hsJ, hst⟩ := exists_lt_mem_of_mem_interior ht
      let y : Y × J := (Classical.choice (inferInstance : Nonempty Y), ⟨s, hsJ⟩)
      refine ⟨⟨f y, mem_image_of_mem f (mem_Iio.mpr hst)⟩,
        isPreconnected_image_of_ordConnected hJ ordConnected_Iio hf⟩
    exact ⟨hge, hlt⟩

end DifferentialGeometry.Topology
