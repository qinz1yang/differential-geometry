module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_pos_of_compact_zero_level {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X × ℝ → ℝ} (hf : ContinuousOn f (univ ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ x, 0 < f (x, 0)) :
    ∃ s0, 0 < s0 ∧ s0 ≤ 1 ∧ ∀ x s, s ∈ Icc (0 : ℝ) s0 → 0 < f (x, s) := by
  let Kbad : Set (X × ℝ) := (univ ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' Iic 0
  have hKc : IsCompact Kbad :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc)
        isClosed_Iic) inter_subset_left
  rcases Kbad.eq_empty_or_nonempty with hE | hNE
  · refine ⟨1, one_pos, le_rfl, fun x s hs => ?_⟩
    by_contra hle
    have hq : (x, s) ∈ Kbad := ⟨⟨mem_univ _, hs⟩, not_lt.mp hle⟩
    rw [hE] at hq
    exact hq
  · obtain ⟨q0, hq0, hmin⟩ := hKc.exists_isMinOn hNE continuous_snd.continuousOn
    have hq0pos : 0 < q0.2 := by
      rcases hq0.1.2.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hq0eq : q0 = (q0.1, 0) := Prod.ext rfl h.symm
        have hle := hq0.2
        rw [hq0eq] at hle
        exact absurd (h0 q0.1) (not_lt.mpr hle)
    refine ⟨min (q0.2 / 2) 1, lt_min (half_pos hq0pos) one_pos, min_le_right _ _, ?_⟩
    intro x s hs
    by_contra hle
    have hq : (x, s) ∈ Kbad :=
      ⟨⟨mem_univ _, hs.1, hs.2.trans (min_le_right _ _)⟩, not_lt.mp hle⟩
    have h1 := hmin hq
    have h2 : s ≤ q0.2 / 2 := hs.2.trans (min_le_left _ _)
    change q0.2 ≤ s at h1
    linarith

end DifferentialGeometry.Topology

namespace IsCompact

theorem exists_compact_superset_mapsTo {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [LocallyCompactSpace Y] {T : Set X} {K : Set Y}
    (hT : IsCompact T) (hK : IsCompact K) {D : Set (X × Y)} (hD : IsOpen D)
    (hTD : T ×ˢ K ⊆ D) {f : X × Y → Z} (hf : ContinuousOn f D) {U : Set Z} (hU : IsOpen U)
    (hmaps : ∀ t ∈ T, ∀ y ∈ K, f (t, y) ∈ U) {W : Set Y} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ K', IsCompact K' ∧ K ⊆ interior K' ∧ K' ⊆ W ∧ T ×ˢ K' ⊆ D ∧ MapsTo f (T ×ˢ K') U := by
  have hA : IsOpen (D ∩ f ⁻¹' U) := hf.isOpen_inter_preimage hD hU
  have hsub : T ×ˢ K ⊆ D ∩ f ⁻¹' U := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact ⟨hTD ⟨ht, hy⟩, hmaps t ht y hy⟩
  obtain ⟨T', V, -, hV, hTT', hKV, hTV⟩ := generalized_tube_lemma hT hK hA hsub
  obtain ⟨K', hK'c, hK'int, hK'VW⟩ :=
    exists_compact_between hK (hV.inter hW) (subset_inter hKV hKW)
  refine ⟨K', hK'c, hK'int, hK'VW.trans inter_subset_right, ?_, ?_⟩
  · intro p hp
    exact (hTV ⟨hTT' hp.1, (hK'VW hp.2).1⟩).1
  · intro p hp
    exact (hTV ⟨hTT' hp.1, (hK'VW hp.2).1⟩).2

theorem exists_image_prod_Icc_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hS : IsCompact S) {T V O : Set Y} {a b : ℝ} (hab : a < b)
    {f : X × ℝ → Y} (hf : ContinuousOn f (S ×ˢ Icc a b)) (hV : MapsTo f (S ×ˢ Icc a b) V)
    (ha : ∀ x ∈ S, f (x, a) ∈ T) (hO : O ∈ 𝓝ˢ[V] T) :
    ∃ c, a < c ∧ c ≤ b ∧ f '' (S ×ˢ Icc a c) ⊆ O := by
  have hpre := hf.preimage_mem_nhdsSetWithin hO
  rw [show (S ×ˢ Icc a b) ∩ f ⁻¹' V = S ×ˢ Icc a b from
    inter_eq_left.mpr hV] at hpre
  have hcenter : S ×ˢ {a} ⊆ (S ×ˢ Icc a b) ∩ f ⁻¹' T := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t = a at ht
    subst t
    exact ⟨⟨hx, le_rfl, hab.le⟩, ha x hx⟩
  obtain ⟨U, hU, hSU⟩ := generalized_tube_lemma_right hS isCompact_singleton
    ((nhdsSetWithin_mono_left hcenter) hpre)
  rw [nhdsSetWithin_singleton, nhdsWithin_Icc_eq_nhdsGE hab] at hU
  obtain ⟨c, hac, hcU⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hU
  refine ⟨min c b, lt_min hac hab, min_le_right _ _, ?_⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  exact hSU ⟨hx, hcU ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩

end IsCompact
