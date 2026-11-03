module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

private theorem f_flow_le {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {f : X → ℝ}
    (hmono : ∀ t, 0 ≤ t → ∀ x, f (φ t x) ≤ f x) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    f (φ t x) ≤ f x :=
  hmono t ht x

private theorem f_flow_antitone {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {f : X → ℝ}
    (hmono : ∀ t, 0 ≤ t → ∀ x, f (φ t x) ≤ f x) (x : X) {s t : ℝ} (hst : s ≤ t) :
    f (φ t x) ≤ f (φ s x) := by
  have h := hmono (t - s) (by linarith) (φ s x)
  rw [← Flow.map_add] at h
  rwa [show t - s + s = t by ring] at h

theorem exists_no_return_neighborhood
    {X : Type*} [TopologicalSpace X] [T2Space X] (φ : Flow ℝ X) {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} {E Γ U : Set X}
    (hE : ∀ x ∈ E, ∃ T : ℝ, 0 ≤ T ∧ f (φ T x) < a)
    (hmono : ∀ t, 0 ≤ t → ∀ x, f (φ t x) ≤ f x)
    (hΓ : IsCompact Γ) (hinv : ∀ t, MapsTo (φ t) Γ Γ)
    (hcomp : IsCompact (f ⁻¹' Icc a b))
    (hU : IsOpen U) (hΓU : Γ ⊆ U) (hstrip : U ⊆ f ⁻¹' Icc a b)
    (hdich : ∀ x, f x ∈ Icc a b → x ∉ U → x ∈ E ∨ ∃ t ≤ 0, b < f (φ t x)) :
    ∃ U' : Set X, IsOpen U' ∧ Γ ⊆ U' ∧ U' ⊆ U ∧
      ∀ x ∈ U', ∀ s t : ℝ, 0 ≤ s → s ≤ t → φ s x ∉ U → φ t x ∉ U' := by
  classical
  set C : Set X := f ⁻¹' Icc a b \ U with hC
  have hCc : IsCompact C := hcomp.diff hU
  have key : ∀ z ∈ C, ∀ T : ℝ, ∃ O N : Set X, IsOpen O ∧ Γ ⊆ O ∧ N ∈ 𝓝 z ∧
      ∀ y ∈ N, ∀ τ ∈ uIcc 0 T, φ τ y ∉ O := by
    intro z hz T
    have hzU : z ∉ U := hz.2
    have hzΓ : z ∉ Γ := fun h => hzU (hΓU h)
    have hcurve : Continuous (fun τ => φ τ z) :=
      φ.cont'.comp (continuous_id.prodMk continuous_const)
    have hA : IsCompact ((fun τ => φ τ z) '' uIcc 0 T) :=
      isCompact_uIcc.image hcurve
    have hdisj : Disjoint Γ ((fun τ => φ τ z) '' uIcc 0 T) := by
      rw [Set.disjoint_left]
      rintro w hw ⟨τ, _, rfl⟩
      apply hzΓ
      have h := hinv (-τ) hw
      rwa [show φ (-τ) (φ τ z) = z by
        rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]] at h
    obtain ⟨O, N', hO, hN', hΓO, hAN', hON'⟩ :=
      SeparatedNhds.of_isCompact_isCompact hΓ hA hdisj
    have hev : ∀ᶠ y in 𝓝 z, ∀ τ ∈ uIcc 0 T, φ τ y ∈ N' := by
      refine isCompact_uIcc.eventually_forall_of_forall_eventually (x₀ := z)
        (P := fun y τ => φ τ y ∈ N') ?_
      intro τ hτ
      have hc : ContinuousAt (fun p : X × ℝ => φ p.2 p.1) (z, τ) :=
        (φ.cont'.comp continuous_swap).continuousAt
      exact hc.preimage_mem_nhds (hN'.mem_nhds (hAN' ⟨τ, hτ, rfl⟩))
    refine ⟨O, _, hO, hΓO, hev, fun y hy τ hτ hmem => ?_⟩
    exact Set.disjoint_left.1 hON' hmem (hy τ hτ)
  have hpt : ∀ z ∈ C, ∃ O N : Set X, IsOpen O ∧ Γ ⊆ O ∧ N ∈ 𝓝 z ∧
      ((∀ y ∈ N, ∀ τ, 0 ≤ τ → f (φ τ y) ∈ Icc a b → φ τ y ∉ O) ∨
        (∀ y ∈ N, ∀ τ, τ ≤ 0 → f (φ τ y) ∈ Icc a b → φ τ y ∉ O)) := by
    intro z hz
    have hzU : z ∉ U := hz.2
    have hzΓ : z ∉ Γ := fun h => hzU (hΓU h)
    rcases hdich z hz.1 hzU with hzE | ⟨T, hT, hTb⟩
    · obtain ⟨T, hT, hTa⟩ := hE z hzE
      obtain ⟨O, N, hO, hΓO, hN, hON⟩ := key z hz T
      have hN₂ : {y | f (φ T y) < a} ∈ 𝓝 z :=
        (hf.comp (φ.continuous_toFun T)).continuousAt.preimage_mem_nhds
          (isOpen_Iio.mem_nhds hTa)
      refine ⟨O, N ∩ {y | f (φ T y) < a}, hO, hΓO, inter_mem hN hN₂, Or.inl ?_⟩
      intro y hy τ hτ hτab hmem
      rcases le_or_gt τ T with hτT | hτT
      · exact hON y hy.1 τ (by rw [uIcc_of_le hT]; exact ⟨hτ, hτT⟩) hmem
      · have h1 : f (φ τ y) ≤ f (φ T y) := f_flow_antitone hmono y hτT.le
        have h2 : f (φ T y) < a := hy.2
        linarith [hτab.1]
    · obtain ⟨O, N, hO, hΓO, hN, hON⟩ := key z hz T
      have hN₂ : {y | b < f (φ T y)} ∈ 𝓝 z :=
        (hf.comp (φ.continuous_toFun T)).continuousAt.preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hTb)
      refine ⟨O, N ∩ {y | b < f (φ T y)}, hO, hΓO, inter_mem hN hN₂, Or.inr ?_⟩
      intro y hy τ hτ hτab hmem
      rcases le_or_gt T τ with hτT | hτT
      · exact hON y hy.1 τ (by rw [uIcc_of_ge hT]; exact ⟨hτT, hτ⟩) hmem
      · have h1 : f (φ T y) ≤ f (φ τ y) := f_flow_antitone hmono y hτT.le
        have h2 : b < f (φ T y) := hy.2
        linarith [hτab.2]
  choose! O N hO hΓO hN hcase using hpt
  obtain ⟨t, htC, hcov⟩ := hCc.elim_nhds_subcover N fun z hz => hN z hz
  refine ⟨U ∩ ⋂ z ∈ t, O z,
    hU.inter (isOpen_biInter_finset fun z hz => hO z (htC z hz)), ?_, inter_subset_left, ?_⟩
  · intro w hw
    exact ⟨hΓU hw, mem_iInter₂.2 fun z hz => hΓO z (htC z hz) hw⟩
  · intro x hx s t' hs hst hsU htU'
    have hxab : f x ∈ Icc a b := hstrip hx.1
    have htab : f (φ t' x) ∈ Icc a b := hstrip htU'.1
    have hsab : f (φ s x) ∈ Icc a b :=
      ⟨htab.1.trans (f_flow_antitone hmono x hst),
        (f_flow_le hmono x hs).trans hxab.2⟩
    have hsC : φ s x ∈ C := ⟨hsab, hsU⟩
    obtain ⟨z, hz, hmem⟩ := mem_iUnion₂.1 (hcov hsC)
    have hzC := htC z hz
    rcases hcase z hzC with h | h
    · have := h _ hmem (t' - s) (sub_nonneg.2 hst)
      rw [← Flow.map_add, show t' - s + s = t' by ring] at this
      exact this htab (mem_iInter₂.1 htU'.2 z hz)
    · have := h _ hmem (-s) (neg_nonpos.2 hs)
      rw [← Flow.map_add, show -s + s = 0 by ring, Flow.map_zero_apply] at this
      exact this hxab (mem_iInter₂.1 hx.2 z hz)

end DifferentialGeometry.Analysis.ODE
