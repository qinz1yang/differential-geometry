module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology

namespace DifferentialGeometry.Topology

private theorem exists_continuousOn_root {Z : Type*} [TopologicalSpace Z] {f : ℝ × Z → ℝ}
    {a b c : ℝ} (hf : Continuous f)
    (hmono : ∀ z, StrictMonoOn (fun t => f (t, z)) (Icc (-b) b))
    (hval : ∀ t ∈ Icc (-b) b, ∀ z, |f (t, z) - t| < c) (hc : 0 < c) (habc : a + c ≤ b) :
    ∃ T : ℝ × Z → ℝ, ContinuousOn T (Icc (-a) a ×ˢ univ) ∧
      ∀ s ∈ Icc (-a) a, ∀ z, T (s, z) ∈ Ioo (-b) b ∧ f (T (s, z), z) = s ∧
        |T (s, z) - s| < c ∧ ∀ t ∈ Icc (-b) b, f (t, z) = s → t = T (s, z) := by
  classical
  have hcont_t : ∀ z, Continuous fun t => f (t, z) := fun z =>
    hf.comp (continuous_id.prodMk continuous_const)
  have hexists : ∀ s ∈ Icc (-a) a, ∀ z, ∃ t ∈ Icc (-b) b, f (t, z) = s := by
    intro s hs z
    have hb : -b ≤ b := by linarith [hs.1, hs.2]
    have h₁ := abs_lt.mp (hval (-b) ⟨le_rfl, hb⟩ z)
    have h₂ := abs_lt.mp (hval b ⟨hb, le_rfl⟩ z)
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hb (hcont_t z).continuousOn
      (show s ∈ Icc (f (-b, z)) (f (b, z)) from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact ⟨t, ht, hts⟩
  let T : ℝ × Z → ℝ := fun p =>
    if h : ∃ t ∈ Icc (-b) b, f (t, p.2) = p.1 then h.choose else 0
  have hTspec : ∀ s ∈ Icc (-a) a, ∀ z, T (s, z) ∈ Icc (-b) b ∧ f (T (s, z), z) = s := by
    intro s hs z
    have h := hexists s hs z
    have hT : T (s, z) = h.choose :=
      show (if h' : ∃ t ∈ Icc (-b) b, f (t, z) = s then h'.choose else 0) = h.choose from
        dite_eq_left_of_eq_true (eq_true h)
    rw [hT]
    exact h.choose_spec
  have hTIoo : ∀ s ∈ Icc (-a) a, ∀ z, T (s, z) ∈ Ioo (-b) b := by
    intro s hs z
    obtain ⟨hT, hfT⟩ := hTspec s hs z
    have hval' := abs_lt.mp (hval _ hT z)
    rw [hfT] at hval'
    refine ⟨lt_of_le_of_ne hT.1 fun h => ?_, lt_of_le_of_ne hT.2 fun h => ?_⟩
    · rw [← h] at hval'; linarith [hs.1, hval'.2]
    · rw [h] at hval'; linarith [hs.2, hval'.1]
  refine ⟨T, ?_, fun s hs z => ⟨hTIoo s hs z, (hTspec s hs z).2, ?_, fun t ht hts => ?_⟩⟩
  · rintro ⟨s₀, z₀⟩ hp
    have hs₀ : s₀ ∈ Icc (-a) a := hp.1
    obtain ⟨hT₀, hfT₀⟩ := hTspec s₀ hs₀ z₀
    have hT₀' := hTIoo s₀ hs₀ z₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    set t₀ := T (s₀, z₀) with ht₀
    set η := min (ε / 2) (min (t₀ + b) (b - t₀) / 2) with hη
    have hηpos : 0 < η := lt_min (by linarith) (by
      have := hT₀'.1; have := hT₀'.2
      exact div_pos (lt_min (by linarith) (by linarith)) two_pos)
    have hη₁ : η ≤ ε / 2 := min_le_left _ _
    have hη₂ : η ≤ min (t₀ + b) (b - t₀) / 2 := min_le_right _ _
    have hη₃ : min (t₀ + b) (b - t₀) ≤ t₀ + b := min_le_left _ _
    have hη₄ : min (t₀ + b) (b - t₀) ≤ b - t₀ := min_le_right _ _
    have hlo_mem : t₀ - η ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
    have hhi_mem : t₀ + η ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
    have hlo : f (t₀ - η, z₀) < s₀ := hfT₀ ▸ hmono z₀ hlo_mem hT₀ (by linarith)
    have hhi : s₀ < f (t₀ + η, z₀) := hfT₀ ▸ hmono z₀ hT₀ hhi_mem (by linarith)
    have hev₁ : ∀ᶠ p in 𝓝 ((s₀, z₀) : ℝ × Z), f (t₀ - η, p.2) < p.1 :=
      ContinuousAt.eventually_lt
        ((hf.comp (continuous_const.prodMk continuous_snd)).continuousAt) continuous_fst.continuousAt
        hlo
    have hev₂ : ∀ᶠ p in 𝓝 ((s₀, z₀) : ℝ × Z), p.1 < f (t₀ + η, p.2) :=
      ContinuousAt.eventually_lt continuous_fst.continuousAt
        ((hf.comp (continuous_const.prodMk continuous_snd)).continuousAt) hhi
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev₁, nhdsWithin_le_nhds hev₂] with
      p hpS h₁ h₂
    obtain ⟨s, z⟩ := p
    obtain ⟨hTp, hfTp⟩ := hTspec s hpS.1 z
    have hgt : t₀ - η < T (s, z) := by
      by_contra hle
      have := (hmono z).monotoneOn hTp hlo_mem (not_lt.mp hle)
      simp only at this h₁
      linarith
    have hlt : T (s, z) < t₀ + η := by
      by_contra hle
      have := (hmono z).monotoneOn hhi_mem hTp (not_lt.mp hle)
      simp only at this h₂
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · obtain ⟨hT, hfT⟩ := hTspec s hs z
    have := hval _ hT z
    rwa [hfT, abs_sub_comm] at this
  · exact (hmono z).injOn ht (hTspec s hs z).1 (hts.trans (hTspec s hs z).2.symm)

theorem nonempty_homeomorph_zero_level_of_graph {Z X : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [TopologicalSpace X] [T2Space X] {P : ℝ × Z → X} {b c : ℝ}
    (hP : ContinuousOn P (Icc (-b) b ×ˢ univ)) (hPinj : InjOn P (Icc (-b) b ×ˢ univ))
    {η : X → ℝ} (hη : Continuous η)
    (hmono : ∀ z, StrictMonoOn (fun t => η (P (t, z))) (Icc (-b) b))
    (hval : ∀ t ∈ Icc (-b) b, ∀ z, |η (P (t, z)) - t| < c) (hc : 0 < c) (hcb : c ≤ b)
    {S : Set X} (hS : ∀ t ∈ Ioo (-b) b, ∀ z, η (P (t, z)) = 0 → P (t, z) ∈ S)
    (hencl : ∀ x ∈ S, η x = 0 → ∃ t ∈ Icc (-b) b, ∃ z, P (t, z) = x) :
    Nonempty ({x // x ∈ S ∧ η x = 0} ≃ₜ Z) := by
  have hb : -b ≤ b := by linarith
  let ρ : ℝ × Z → ℝ × Z := fun q => (max (-b) (min b q.1), q.2)
  have hρc : Continuous ρ :=
    ((continuous_const.max (continuous_const.min continuous_fst))).prodMk continuous_snd
  have hρmem : ∀ q, ρ q ∈ Icc (-b) b ×ˢ (univ : Set Z) := fun q =>
    ⟨⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩, mem_univ _⟩
  have hρid : ∀ t ∈ Icc (-b) b, ∀ z, ρ (t, z) = (t, z) := by
    intro t ht z
    simp only [ρ, min_eq_right ht.2, max_eq_right ht.1]
  let f : ℝ × Z → ℝ := fun q => η (P (ρ q))
  have hf : Continuous f := hη.comp (hP.comp_continuous hρc hρmem)
  have hfeq : ∀ t ∈ Icc (-b) b, ∀ z, f (t, z) = η (P (t, z)) := by
    intro t ht z
    simp only [f, hρid t ht z]
  have hfmono : ∀ z, StrictMonoOn (fun t => f (t, z)) (Icc (-b) b) := by
    intro z s hs t ht hst
    simp only [hfeq s hs z, hfeq t ht z]
    exact hmono z hs ht hst
  have hfval : ∀ t ∈ Icc (-b) b, ∀ z, |f (t, z) - t| < c := by
    intro t ht z
    rw [hfeq t ht z]
    exact hval t ht z
  obtain ⟨T, hTc, hT⟩ := exists_continuousOn_root (a := 0) hf hfmono hfval hc (by linarith)
  have h0 : (0 : ℝ) ∈ Icc (-0 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have hTmem : ∀ z, T (0, z) ∈ Icc (-b) b := fun z => Ioo_subset_Icc_self (hT 0 h0 z).1
  have hTroot : ∀ z, η (P (T (0, z), z)) = 0 := fun z => by
    rw [← hfeq _ (hTmem z) z]
    exact (hT 0 h0 z).2.1
  let G : Z → {x // x ∈ S ∧ η x = 0} := fun z =>
    ⟨P (T (0, z), z), hS _ (hT 0 h0 z).1 z (hTroot z), hTroot z⟩
  have hT0c : Continuous fun z : Z => T (0, z) :=
    hTc.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨h0, mem_univ _⟩
  have hGc : Continuous G :=
    (hP.comp_continuous (hT0c.prodMk continuous_id) fun z => ⟨hTmem z, mem_univ _⟩).subtype_mk _
  have hGinj : Injective G := by
    intro z z' h
    have h' := hPinj ⟨hTmem z, mem_univ _⟩ ⟨hTmem z', mem_univ _⟩ (congrArg Subtype.val h)
    exact congrArg Prod.snd h'
  have hGsurj : Surjective G := by
    rintro ⟨x, hxS, hx0⟩
    obtain ⟨t, ht, z, rfl⟩ := hencl x hxS hx0
    have htT : t = T (0, z) := (hT 0 h0 z).2.2.2 t ht (by rw [hfeq t ht z]; exact hx0)
    exact ⟨z, Subtype.ext (by simp only [G, ← htT])⟩
  exact ⟨(hGc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hGinj, hGsurj⟩)).symm⟩

end DifferentialGeometry.Topology
