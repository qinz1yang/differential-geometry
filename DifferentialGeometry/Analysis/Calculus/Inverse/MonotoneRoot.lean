module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_continuousOn_unique_root {Z : Type*} [TopologicalSpace Z] {f : ℝ × Z → ℝ} {a b c : ℝ}
    (hf : Continuous f) (hmono : ∀ z, StrictMonoOn (fun t => f (t, z)) (Icc (-b) b))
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

theorem exists_continuousOn_root_of_deriv {Z : Type*} [TopologicalSpace Z] {f : ℝ × Z → ℝ}
    {a b c : ℝ} (hf : Continuous f)
    (hderiv : ∀ z, ∀ t ∈ Ioo (-b) b, 0 < deriv (fun t => f (t, z)) t)
    (hval : ∀ t ∈ Icc (-b) b, ∀ z, |f (t, z) - t| < c) (hc : 0 < c) (habc : a + c ≤ b) :
    ∃ T : ℝ × Z → ℝ, ContinuousOn T (Icc (-a) a ×ˢ univ) ∧
      ∀ s ∈ Icc (-a) a, ∀ z, T (s, z) ∈ Ioo (-b) b ∧ f (T (s, z), z) = s ∧
        |T (s, z) - s| < c ∧ ∀ t ∈ Icc (-b) b, f (t, z) = s → t = T (s, z) := by
  refine DifferentialGeometry.Analysis.exists_continuousOn_unique_root hf (fun z => ?_) hval hc habc
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hf.comp (continuous_id.prodMk continuous_const)).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  exact hderiv z t ht

theorem exists_continuous_inverse_of_strictMonoOn {g : ℝ → ℝ} {L c : ℝ} (hL : 0 ≤ L)
    (hg : ContinuousOn g (Icc (-L) L)) (hmono : StrictMonoOn g (Icc (-L) L))
    (hlo : g (-L) < -c) (hhi : c < g L) :
    ∃ h : Ioo (-c) c → ℝ, Continuous h ∧ ∀ a, h a ∈ Ioo (-L) L ∧ g (h a) = a := by
  by_cases hc : c ≤ 0
  · refine ⟨fun _ => 0, continuous_const, fun a => ?_⟩
    exact absurd (a.2.1.trans a.2.2) (by linarith)
  push Not at hc
  have hLL : -L ≤ L := by linarith
  let s : Set ℝ := {t | t ∈ Icc (-L) L ∧ g t ∈ Ioo (-c) c}
  have hs : s.OrdConnected := by
    refine ⟨fun x hx y hy t ht => ⟨⟨hx.1.1.trans ht.1, ht.2.trans hy.1.2⟩, ?_, ?_⟩⟩
    · exact lt_of_lt_of_le hx.2.1
        (hmono.monotoneOn hx.1 ⟨hx.1.1.trans ht.1, ht.2.trans hy.1.2⟩ ht.1)
    · exact lt_of_le_of_lt
        (hmono.monotoneOn ⟨hx.1.1.trans ht.1, ht.2.trans hy.1.2⟩ hy.1 ht.2) hy.2.2
  have _ := hs
  let φ : s → Ioo (-c) c := fun t => ⟨g t, t.2.2⟩
  have hφmono : StrictMono φ := fun a b hab => hmono a.2.1 b.2.1 hab
  have hφsurj : Surjective φ := by
    intro a
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hLL hg
      (show (a : ℝ) ∈ Icc (g (-L)) (g L) from ⟨by linarith [a.2.1], by linarith [a.2.2]⟩)
    refine ⟨⟨t, ht, ?_⟩, Subtype.ext hgt⟩
    rw [hgt]
    exact a.2
  let iso : s ≃o Ioo (-c) c := StrictMono.orderIsoOfSurjective φ hφmono hφsurj
  have hiso : ∀ a, g (iso.symm a : ℝ) = a := fun a =>
    congrArg Subtype.val (iso.apply_symm_apply a)
  refine ⟨fun a => (iso.symm a : ℝ), continuous_subtype_val.comp iso.symm.continuous,
    fun a => ⟨⟨?_, ?_⟩, hiso a⟩⟩
  · rcases (iso.symm a).2.1.1.eq_or_lt with h | h
    · have h' := hiso a
      rw [← h] at h'
      linarith [a.2.1]
    · exact h
  · rcases (iso.symm a).2.1.2.eq_or_lt with h | h
    · have h' := hiso a
      rw [h] at h'
      linarith [a.2.2]
    · exact h

end DifferentialGeometry.Analysis
