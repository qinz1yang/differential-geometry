module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set Filter
open scoped Topology

theorem Set.OrdConnected.exists_Icc_subset_mem_nhdsWithin
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {J : Set α} {t₀ t : α} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∃ a b, t₀ ∈ Icc a b ∧ t ∈ Icc a b ∧ Icc a b ⊆ J ∧ Icc a b ∈ 𝓝[J] t := by
  have hlower : ∃ a ∈ J, a ≤ t₀ ∧ a ≤ t ∧ Ici a ∈ 𝓝[J] t := by
    by_cases h : ∃ l ∈ J, l < t
    · obtain ⟨l, hl, hlt⟩ := h
      refine ⟨min t₀ l, ?_, min_le_left _ _, (min_le_right _ _).trans hlt.le, ?_⟩
      · rcases le_total t₀ l with hle | hle
        · simpa only [min_eq_left hle] using ht₀
        · simpa only [min_eq_right hle] using hl
      · exact mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ((min_le_right _ _).trans_lt hlt))
    · refine ⟨min t₀ t, ?_, min_le_left _ _, min_le_right _ _, ?_⟩
      · rcases le_total t₀ t with hle | hle
        · simpa only [min_eq_left hle] using ht₀
        · simpa only [min_eq_right hle] using ht
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (min_le_right _ _).trans (not_lt.mp (fun hrt => h ⟨r, hr, hrt⟩))
  have hupper : ∃ b ∈ J, t₀ ≤ b ∧ t ≤ b ∧ Iic b ∈ 𝓝[J] t := by
    by_cases h : ∃ r ∈ J, t < r
    · obtain ⟨r, hr, htr⟩ := h
      refine ⟨max t₀ r, ?_, le_max_left _ _, htr.le.trans (le_max_right _ _), ?_⟩
      · rcases le_total t₀ r with hle | hle
        · simpa only [max_eq_right hle] using hr
        · simpa only [max_eq_left hle] using ht₀
      · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (htr.trans_le (le_max_right _ _)))
    · refine ⟨max t₀ t, ?_, le_max_left _ _, le_max_right _ _, ?_⟩
      · rcases le_total t₀ t with hle | hle
        · simpa only [max_eq_right hle] using ht
        · simpa only [max_eq_left hle] using ht₀
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (not_lt.mp (fun htr => h ⟨r, hr, htr⟩)).trans (le_max_right _ _)
  obtain ⟨a, ha, ha₀, hat, hna⟩ := hlower
  obtain ⟨b, hb, hb₀, htb, hnb⟩ := hupper
  exact ⟨a, b, ⟨ha₀, hb₀⟩, ⟨hat, htb⟩, hJ.out ha hb, Filter.inter_mem hna hnb⟩

theorem Set.OrdConnected.exists_Icc_mem_subset_of_mem_nhdsWithin
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {J U : Set α} {t : α} (hJ : J.OrdConnected) (ht : t ∈ J)
    (hU : U ∈ 𝓝[J] t) :
    ∃ a b, t ∈ Icc a b ∧ Icc a b ∈ 𝓝[J] t ∧ Icc a b ⊆ J ∩ U := by
  obtain ⟨a, b, hat, _, hab, hn⟩ := hJ.exists_Icc_subset_mem_nhdsWithin ht ht
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨c, d, hct, hcd, hcV⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  refine ⟨a ⊔ c, b ⊓ d, ?_, ?_, ?_⟩
  · rw [← Icc_inter_Icc]
    exact ⟨hat, hct⟩
  · rw [← Icc_inter_Icc]
    exact inter_mem hn (mem_nhdsWithin_of_mem_nhds hcd)
  · rw [← Icc_inter_Icc]
    intro x hx
    exact ⟨hab hx.1, hVU ⟨hcV hx.2, hab hx.1⟩⟩

theorem ContinuousWithinAt.exists_mapsTo_Icc_prod_nhds {α M N : Type*}
    [LinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
    [TopologicalSpace M] [TopologicalSpace N]
    {G : α × M → N} {s T : α} (hst : s < T) {x : M} {U : Set N}
    (hG : ContinuousWithinAt G (Icc s T ×ˢ (univ : Set M)) (T, x))
    (hU : U ∈ 𝓝 (G (T, x))) :
    ∃ s' : α, s ≤ s' ∧ s' < T ∧ ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      MapsTo G (Icc s' T ×ˢ V) U := by
  have hpre := hG.preimage_mem_nhdsWithin hU
  rcases mem_nhdsWithin_prod_iff.mp hpre with ⟨A, hA, B, hB, hAB⟩
  rw [nhdsWithin_Icc_eq_nhdsLE hst] at hA
  rw [nhdsWithin_univ] at hB
  rcases (mem_nhdsLE_iff_exists_mem_Ico_Ioc_subset hst).mp hA with ⟨l, hl, hlA⟩
  rcases exists_between hl.2 with ⟨s', hls', hs'T⟩
  rcases mem_nhds_iff.mp hB with ⟨V, hVB, hVopen, hxV⟩
  refine ⟨s', le_trans hl.1 hls'.le, hs'T, V, hVopen, hxV, ?_⟩
  rintro p ⟨⟨ht1, ht2⟩, hxV'⟩
  exact hAB ⟨hlA ⟨lt_of_lt_of_le hls' ht1, ht2⟩, hVB hxV'⟩

theorem ContinuousOn.exists_mapsTo_Icc_prod_nhds {α M N : Type*}
    [LinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
    [TopologicalSpace M] [TopologicalSpace N]
    {G : α × M → N} {s T : α} (hst : s < T) {x : M}
    {U : Set N} (hU : IsOpen U) (hxU : G (T, x) ∈ U)
    (hG : ContinuousOn G (Icc s T ×ˢ (univ : Set M))) :
    ∃ s' : α, s ≤ s' ∧ s' < T ∧ ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      MapsTo G (Icc s' T ×ˢ V) U := by
  exact (hG (T, x) ⟨⟨hst.le, le_rfl⟩, mem_univ _⟩).exists_mapsTo_Icc_prod_nhds
    hst (hU.mem_nhds hxU)

section

variable {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]

theorem ContinuousWithinAt.exists_mapsTo_Icc_prod_open
    {F : ℝ × A → M} {a b t : ℝ} {s : Set A} {z : A} {U : Set M}
    (hF : ContinuousWithinAt F (Icc a b ×ˢ s) (t, z))
    (ht : t ∈ Ico a b) (hs : IsOpen s) (hz : z ∈ s) (hU : U ∈ 𝓝 (F (t, z))) :
    ∃ c d : ℝ, c < d ∧ t ∈ Icc c d ∧ Icc c d ∈ 𝓝[Icc a b] t ∧ Icc c d ⊆ Icc a b ∧
      ∃ V : Set A, IsOpen V ∧ z ∈ V ∧ V ⊆ s ∧ MapsTo F (Icc c d ×ˢ V) U := by
  have hpre := hF.preimage_mem_nhdsWithin hU
  rcases mem_nhdsWithin_prod_iff.mp hpre with ⟨C, hC, V, hV, hCV⟩
  rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hz)] at hV
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hC with ⟨B, hB, hBC⟩
  rcases mem_nhds_iff_exists_Ioo_subset.mp hB with ⟨l, r, ⟨hlt, htr⟩, hlr⟩
  rcases exists_between hlt with ⟨l', hll', hl't⟩
  rcases exists_between (lt_min htr ht.2) with ⟨r', htr', hr'rb⟩
  rcases mem_nhds_iff.mp (inter_mem hV (hs.mem_nhds hz)) with ⟨W, hWV, hW, hzW⟩
  refine ⟨max a l', r', max_lt_iff.mpr ⟨ht.1.trans_lt htr', hl't.trans htr'⟩,
    ⟨max_le ht.1 hl't.le, htr'.le⟩, ?_, ?_, W, hW, hzW, ?_, ?_⟩
  · have hnl : Icc l' r' ∈ 𝓝 t := Icc_mem_nhds hl't htr'
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnl] with q hq hqr
    exact ⟨max_le hq.1 hqr.1, hqr.2⟩
  · intro q hq
    exact ⟨(le_max_left _ _).trans hq.1, hq.2.trans (lt_min_iff.mp hr'rb).2.le⟩
  · intro q hq
    exact (hWV hq).2
  · rintro ⟨q, y⟩ ⟨hq, hy⟩
    apply hCV
    refine ⟨hBC ⟨?_, ?_⟩, (hWV hy).1⟩
    · exact hlr ⟨hll'.trans_le ((le_max_right _ _).trans hq.1), hq.2.trans_lt (lt_min_iff.mp hr'rb).1⟩
    · exact ⟨(le_max_left _ _).trans hq.1, hq.2.trans (lt_min_iff.mp hr'rb).2.le⟩

end

namespace DifferentialGeometry.Topology

theorem exists_Icc_superset_subset_of_isOpen {U : Set ℝ} {a b : ℝ} (hab : a < b)
    (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U) :
    ∃ alpha omega : ℝ, alpha < a ∧ b < omega ∧ Set.Icc alpha omega ⊆ U := by
  obtain ⟨l, u, ha, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hsub ⟨le_rfl, hab.le⟩))
  obtain ⟨v, w, hb, hvw⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hsub ⟨hab.le, le_rfl⟩))
  refine ⟨(l + a) / 2, (b + w) / 2, by linarith [ha.1], by linarith [hb.2], ?_⟩
  intro t ht
  by_cases hta : t < a
  · apply hlu
    constructor <;> linarith [ht.1, ha.1, ha.2]
  by_cases hbt : b < t
  · apply hvw
    constructor <;> linarith [ht.2, hb.1, hb.2]
  exact hsub ⟨le_of_not_gt hta, le_of_not_gt hbt⟩

theorem exists_Ioo_subset_compl_of_isClosed {F : Set ℝ} (hF : IsClosed F)
    (h0 : 0 ∈ F) (h1 : 1 ∈ F) (hne : ¬ Set.Icc (0 : ℝ) 1 ⊆ F) :
    ∃ a b : ℝ, a ∈ F ∧ b ∈ F ∧ a < b ∧ Set.Ioo a b ⊆ Fᶜ := by
  obtain ⟨x, hxI, hxF⟩ := Set.not_subset.mp hne
  have hx0 : 0 < x := lt_of_le_of_ne hxI.1 (fun h => hxF (h ▸ h0))
  have hx1 : x < 1 := lt_of_le_of_ne hxI.2 (fun h => hxF (h.symm ▸ h1))
  have hleft : IsCompact (Set.Icc 0 x ∩ F) :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter hF) inter_subset_left
  have hright : IsCompact (Set.Icc x 1 ∩ F) :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter hF) inter_subset_left
  obtain ⟨a, ha, hmax⟩ := hleft.exists_isGreatest
    ⟨0, ⟨⟨le_rfl, hx0.le⟩, h0⟩⟩
  obtain ⟨b, hb, hmin⟩ := hright.exists_isLeast
    ⟨1, ⟨⟨hx1.le, le_rfl⟩, h1⟩⟩
  have hax : a < x := lt_of_le_of_ne ha.1.2 (fun h => hxF (h ▸ ha.2))
  have hxb : x < b := lt_of_le_of_ne hb.1.1 (fun h => hxF (h.symm ▸ hb.2))
  refine ⟨a, b, ha.2, hb.2, hax.trans hxb, ?_⟩
  intro y hy hyF
  rcases le_or_gt y x with hyx | hxy
  · have hyL : y ∈ Set.Icc 0 x ∩ F :=
      ⟨⟨ha.1.1.trans hy.1.le, hyx⟩, hyF⟩
    exact (not_le_of_gt hy.1) (hmax hyL)
  · have hyR : y ∈ Set.Icc x 1 ∩ F :=
      ⟨⟨hxy.le, hy.2.le.trans hb.1.2⟩, hyF⟩
    exact (not_le_of_gt hy.2) (hmin hyR)

theorem isOpen_setOf_pos_Icc_subset {U : Set ℝ} (hU : IsOpen U) :
    IsOpen {t : ℝ | 0 < t ∧ Set.Icc 0 t ⊆ U} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨alpha, omega, halpha, htomega, hsub⟩ :=
    exists_Icc_superset_subset_of_isOpen ht.1 hU ht.2
  refine mem_nhds_iff.mpr ⟨Set.Ioo 0 omega, ?_, isOpen_Ioo, ⟨ht.1, htomega⟩⟩
  intro s hs
  exact ⟨hs.1, (Set.Icc_subset_Icc halpha.le hs.2.le).trans hsub⟩

theorem exists_dense_seq_Icc {beta psiT : Real} (hbeta : beta <= psiT) :
    exists e : Nat -> Real,
      (forall n : Nat, e n ∈ Set.Icc beta psiT) /\
      forall t, t ∈ Set.Icc beta psiT -> forall delta : Real, 0 < delta ->
        exists n : Nat, |t - e n| < delta := by
  classical
  let X := {t : Real // t ∈ Set.Icc beta psiT}
  have hneX : Nonempty X := ⟨⟨beta, by exact ⟨le_rfl, hbeta⟩⟩⟩
  let eX : Nat -> X := TopologicalSpace.denseSeq X
  have hdenseX : DenseRange eX := TopologicalSpace.denseRange_denseSeq X
  refine ⟨fun n => (eX n).1, ?_, ?_⟩
  · intro n
    exact (eX n).2
  · intro t ht delta hdelta
    let tx : X := ⟨t, ht⟩
    obtain ⟨n, hn⟩ := hdenseX.exists_dist_lt tx hdelta
    refine ⟨n, ?_⟩
    simpa [tx, eX, X, Subtype.dist_eq, Real.dist_eq] using hn

end DifferentialGeometry.Topology
