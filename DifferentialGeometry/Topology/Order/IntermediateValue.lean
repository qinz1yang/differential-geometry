module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open Set
open scoped Topology

theorem IsPreconnected.forall_mem_Ioo_of_forall_ne {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (hf : ContinuousOn f I) {a b : ℝ}
    (hne : ∀ y ∈ I, f y ≠ a ∧ f y ≠ b) {y₀ : ℝ} (hy₀ : y₀ ∈ I) (hab : f y₀ ∈ Ioo a b) :
    ∀ y ∈ I, f y ∈ Ioo a b := by
  intro y hy
  constructor
  · by_contra h
    obtain ⟨x, hx, hxa⟩ := hI.intermediate_value hy hy₀ hf
      (show a ∈ Icc (f y) (f y₀) from ⟨le_of_not_gt h, hab.1.le⟩)
    exact (hne x hx).1 hxa
  · by_contra h
    obtain ⟨x, hx, hxb⟩ := hI.intermediate_value hy₀ hy hf
      (show b ∈ Icc (f y₀) (f y) from ⟨hab.2.le, le_of_not_gt h⟩)
    exact (hne x hx).2 hxb

theorem ContinuousOn.exists_eq_and_forall_gt
    {α β : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderTopology α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    {f : α → β} {a b : α} {c : β}
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) (ha : f a ≤ c) (hb : c < f b) :
    ∃ s ∈ Ico a b, f s = c ∧ ∀ t ∈ Ioc s b, c < f t := by
  have hne : (Icc a b ∩ f ⁻¹' {c}).Nonempty := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hab hf ⟨ha, hb.le⟩
    exact ⟨s, hs, hfs⟩
  have hcompact : IsCompact (Icc a b ∩ f ⁻¹' {c}) :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, hs, hmax⟩ := hcompact.exists_isGreatest hne
  have hfs : f s = c := hs.2
  have hsb : s < b := lt_of_le_of_ne hs.1.2 (by intro h; subst s; exact hb.ne' hfs)
  refine ⟨s, ⟨hs.1.1, hsb⟩, hfs, fun t ht => ?_⟩
  by_contra h
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.2
    (hf.mono (Icc_subset_Icc (hs.1.1.trans ht.1.le) le_rfl))
    ⟨le_of_not_gt h, hb.le⟩
  exact (not_lt_of_ge (hmax ⟨⟨hs.1.1.trans (ht.1.le.trans hu.1), hu.2⟩, hfu⟩))
    (ht.1.trans_le hu.1)

theorem ContinuousOn.exists_first_level_of_compact
    {α β X : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderTopology α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    [TopologicalSpace X] [CompactSpace X]
    {f : α × X → β} {a b : α} {c : β}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) (hab : a ≤ b)
    (ha : ∀ x : X, f (a, x) < c) (hb : ∃ x : X, c ≤ f (b, x)) :
    ∃ t ∈ Ioc a b, ∃ x : X, f (t, x) = c ∧
      (∀ s ∈ Ico a t, ∀ y : X, f (s, y) < c) ∧
      ∀ y : X, f (t, y) ≤ c := by
  let K : Set (α × X) := {p ∈ Icc a b ×ˢ univ | c ≤ f p}
  have hKclosed : IsClosed K :=
    (isClosed_Icc.prod isClosed_univ).isClosed_le continuousOn_const hf
  have hKcompact : IsCompact K :=
    (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set X))).of_isClosed_subset
      hKclosed (fun _ hp => hp.1)
  have hKnonempty : K.Nonempty := by
    obtain ⟨x, hx⟩ := hb
    exact ⟨(b, x), ⟨⟨hab, le_rfl⟩, mem_univ x⟩, hx⟩
  obtain ⟨p, hp, hmin⟩ := hKcompact.exists_isMinOn hKnonempty continuous_fst.continuousOn
  have hbelow : ∀ s ∈ Icc a p.1, ∀ y : X, f (s, y) ≤ c := by
    intro s hs y
    by_contra h
    have hhigh : c < f (s, y) := lt_of_not_ge h
    have hcs : ContinuousOn (fun t => f (t, y)) (Icc a s) :=
      hf.comp (f := fun t : α => (t, y))
        (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨⟨ht.1, ht.2.trans (hs.2.trans hp.1.1.2)⟩, mem_univ y⟩)
    obtain ⟨t, ht, heq⟩ := intermediate_value_Ico hs.1 hcs ⟨(ha y).le, hhigh⟩
    have htK : (t, y) ∈ K :=
      ⟨⟨⟨ht.1, ht.2.le.trans (hs.2.trans hp.1.1.2)⟩, mem_univ y⟩, heq.symm.le⟩
    exact (not_lt_of_ge (hmin htK)) (ht.2.trans_le hs.2)
  have heq : f p = c := le_antisymm (hbelow p.1 ⟨hp.1.1.1, le_rfl⟩ p.2) hp.2
  have hapt : a < p.1 := lt_of_le_of_ne hp.1.1.1 (fun hap =>
    (ha p.2).ne (by simpa only [hap] using heq))
  refine ⟨p.1, ⟨hapt, hp.1.1.2⟩, p.2, heq, ?_, hbelow p.1 ⟨hapt.le, le_rfl⟩⟩
  intro s hs y
  by_contra h
  have hsK : (s, y) ∈ K :=
    ⟨⟨⟨hs.1, hs.2.le.trans hp.1.1.2⟩, mem_univ y⟩, le_of_not_gt h⟩
  exact (not_lt_of_ge (hmin hsK)) hs.2

theorem IsPreconnected.exists_eq_of_mem_closure
    {X α : Type*} [TopologicalSpace X] [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {U : Set X} (hU : IsPreconnected U) {f : X → α}
    (hf : ContinuousOn f (closure U)) {a b : X} (ha : a ∈ closure U) (hb : b ∈ U)
    {c : α} (hac : f a < c) (hbc : c ≤ f b) : ∃ z ∈ U, f z = c := by
  have hpre : f ⁻¹' Iio c ∈ 𝓝[closure U] a :=
    (hf.continuousWithinAt ha).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hac)
  have hpreU : f ⁻¹' Iio c ∈ 𝓝[U] a := nhdsWithin_mono a subset_closure hpre
  have hpreUU : f ⁻¹' Iio c ∩ U ∈ 𝓝[U] a := Filter.inter_mem hpreU self_mem_nhdsWithin
  obtain ⟨a', ha'c, ha'U⟩ :=
    (mem_closure_iff_nhdsWithin_neBot.mp ha).nonempty_of_mem hpreUU
  obtain ⟨z, hzU, hzc⟩ := hU.intermediate_value ha'U hb (hf.mono subset_closure)
    ⟨le_of_lt ha'c, hbc⟩
  exact ⟨z, hzU, hzc⟩

theorem ContinuousOn.exists_interval_between_levels
    {f : ℝ → ℝ} {ell A B : ℝ} (hell : 0 < ell)
    (hf : ContinuousOn f (Icc 0 ell)) (h0 : f 0 < A) (hAB : A < B) (hB : B < f ell) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < ell ∧ f a = A ∧ f b = B ∧
      ∀ t ∈ Icc a b, A ≤ f t ∧ f t ≤ B := by
  let h : ℝ × Unit → ℝ := fun p => f p.1
  have hh : ContinuousOn h (Icc 0 ell ×ˢ univ) := hf.comp continuous_fst.continuousOn (fun _ ht => ht.1)
  obtain ⟨b, hb, _, hfb, hbefore, hball⟩ :=
    hh.exists_first_level_of_compact hell.le (by intro _; exact h0.trans hAB)
      ⟨(), hB.le⟩
  have hbend : b < ell := lt_of_le_of_ne hb.2 (fun heq => hB.ne' (heq ▸ hfb))
  have hfb' : f b = B := hfb
  obtain ⟨a, ha, hfa, hafter⟩ :=
    (hf.mono (Icc_subset_Icc le_rfl hb.2)).exists_eq_and_forall_gt hb.1.le h0.le
      (hAB.trans_eq hfb'.symm)
  have hapos : 0 < a := lt_of_le_of_ne ha.1 (fun heq => h0.ne (heq ▸ hfa))
  refine ⟨a, b, hapos, ha.2, hbend, hfa, hfb', ?_⟩
  intro t ht
  constructor
  · rcases lt_or_eq_of_le ht.1 with hat | rfl
    · exact (hafter t ⟨hat, ht.2⟩).le
    · exact hfa.ge
  · rcases lt_or_eq_of_le ht.2 with htb | rfl
    · exact (hbefore t ⟨ha.1.trans ht.1, htb⟩ ()).le
    · exact hfb'.le

namespace Set

theorem isPreconnected_Ioo_image_of_ne {S : Set ℂ} (hS : IsPreconnected S) {g : ℂ → ℝ}
    (hg : ContinuousOn g S) {a b : ℝ} (ha : ∀ z ∈ S, g z ≠ a) (hb : ∀ z ∈ S, g z ≠ b)
    {z₀ : ℂ} (hz₀ : z₀ ∈ S) (h₀ : a < g z₀ ∧ g z₀ < b) : ∀ z ∈ S, a < g z ∧ g z < b := by
  intro z hz
  constructor
  · by_contra h
    obtain ⟨w, hw, hwa⟩ := hS.intermediate_value hz hz₀ hg
      (show a ∈ Icc (g z) (g z₀) from ⟨le_of_not_gt h, h₀.1.le⟩)
    exact ha w hw hwa
  · by_contra h
    obtain ⟨w, hw, hwb⟩ := hS.intermediate_value hz₀ hz hg
      (show b ∈ Icc (g z₀) (g z) from ⟨h₀.2.le, le_of_not_gt h⟩)
    exact hb w hw hwb

end Set
