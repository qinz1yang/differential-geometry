import DifferentialGeometry.Topology.Morse.Strip.Defs
import DifferentialGeometry.Topology.Morse.Strip.StripFlow

set_option autoImplicit false

open Set Filter Function

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Morse

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem exists_level_retraction (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    {c : ℝ} (hc : c ∈ Ioo a b) (hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c) :
    (∃ U : Set M, IsOpen U ∧
      {x | f x ∈ Icc a b ∧ ∃ t, f (D.flow t x) = c} = U ∩ f ⁻¹' Icc a b) ∧
    ∃ r : M → M, ContinuousOn r {x | f x ∈ Icc a b ∧ ∃ t, f (D.flow t x) = c} ∧
      (∀ x, f x ∈ Icc a b → (∃ t, f (D.flow t x) = c) →
        f (r x) = c ∧ ∃ t, r x = D.flow t x) ∧
      ∀ x, f x = c → r x = x := by
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hfc : Continuous f := hfs.continuous
  have hcI : c ∈ Icc a b := ⟨hc.1.le, hc.2.le⟩
  have hcS : ∀ p hp, ∀ y ∈ D.smallBall p hp, f y ≠ c := fun p hp y hy =>
    hcU p hp y (D.smallBall_subset_closedSmallBall p hp hy)
  have hcU' : ∀ y, f y = c → dfV I f D.V y = -1 := fun y hy =>
    D.dfV_eq_neg_one_of_level hcI hcS hy
  have huniq : ∀ {x : M} {t t' : ℝ}, f (D.flow t x) = c → f (D.flow t' x) = c → t = t' :=
    fun ht ht' => GradientLikeStrip.flow_level_unique hfs hcU' ht ht'
  have hlevelΩ : ∀ y, f y = c → y ∈ D.regularFlowDomain c := by
    intro y hy
    refine ⟨by rw [hy]; exact hc, fun s hs p hp => ?_⟩
    rw [hy, sub_self, uIcc_self, mem_singleton_iff] at hs
    rw [hs, GradientLikeStrip.flow_zero]
    exact fun hmem => hcU p hp y hmem hy
  have hΩreach : ∀ (x : M) (t : ℝ), D.flow t x ∈ D.regularFlowDomain c →
      f (D.flow (t + (f (D.flow t x) - c)) x) = c := by
    intro x t ht
    have h := GradientLikeStrip.f_π hfs hcI ht
    rw [GradientLikeStrip.π, GradientLikeStrip.flow_flow] at h
    exact h
  refine ⟨⟨⋃ t : ℝ, D.flow t ⁻¹' D.regularFlowDomain c,
    isOpen_iUnion fun t => (D.isOpen_regularFlowDomain hfc c).preimage (D.continuous_flow t), ?_⟩, ?_⟩
  · ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨hx, t, ht⟩
      exact ⟨⟨t, hlevelΩ _ ht⟩, hx⟩
    · rintro ⟨⟨t, ht⟩, hx⟩
      exact ⟨hx, _, hΩreach x t ht⟩
  classical
  let r : M → M := fun x =>
    if h : ∃ t, f (D.flow t x) = c then D.flow (Classical.choose h) x else x
  have hr : ∀ x t, f (D.flow t x) = c → r x = D.flow t x := by
    intro x t ht
    have h : ∃ t, f (D.flow t x) = c := ⟨t, ht⟩
    simp only [r, h, ↓reduceDIte]
    rw [huniq (Classical.choose_spec h) ht]
  refine ⟨r, ?_, ?_, ?_⟩
  · rintro x₀ ⟨-, t₀, ht₀⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hg : Continuous (fun x => D.π c (D.flow t₀ x)) :=
      (D.continuous_π hfs c).comp (D.continuous_flow t₀)
    refine hg.continuousAt.congr ?_
    have hN : D.flow t₀ ⁻¹' D.regularFlowDomain c ∈ 𝓝 x₀ :=
      ((D.isOpen_regularFlowDomain hfc c).preimage (D.continuous_flow t₀)).mem_nhds (hlevelΩ _ ht₀)
    filter_upwards [hN] with x hx
    rw [hr x _ (hΩreach x t₀ hx), GradientLikeStrip.π, GradientLikeStrip.flow_flow]
  · intro x _ hx
    obtain ⟨t, ht⟩ := hx
    rw [hr x t ht]
    exact ⟨ht, t, rfl⟩
  · intro x hx
    rw [hr x 0 (by rw [GradientLikeStrip.flow_zero]; exact hx), GradientLikeStrip.flow_zero]

end DifferentialGeometry.Topology.Morse
