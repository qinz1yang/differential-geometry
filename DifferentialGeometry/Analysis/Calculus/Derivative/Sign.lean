module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section

section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_sign_halfline_of_simple_zero
    {g : ℝ → ℝ} {t₀ : ℝ} (hg : ContDiffAt ℝ 1 g t₀) (h0 : g t₀ = 0)
    (hne : deriv g t₀ ≠ 0) :
    ∃ σ δ : ℝ, σ * σ = 1 ∧ 0 < δ ∧
      ∀ t ∈ Set.Ioo (-δ) δ, (0 ≤ g (t₀ + σ * t) ↔ 0 ≤ t) := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hgu' : ContDiffOn ℝ 1 g (Metric.ball t₀ ε) := hgu.mono hball
  have hgc : ContinuousOn g (Metric.ball t₀ ε) := hgu'.continuousOn
  have hdc : ContinuousOn (deriv g) (Metric.ball t₀ ε) :=
    hgu'.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hset : Metric.ball t₀ ε ∩ deriv g ⁻¹' Iio 0 ∈ 𝓝 t₀ :=
      (hdc.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio).mem_nhds
        ⟨Metric.mem_ball_self hε, hneg⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hset
    have hsub : Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ Metric.ball t₀ ε ∩ deriv g ⁻¹' Iio 0 := by
      intro t ht
      exact hδsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith only [ht.1, ht.2])
    have hanti : StrictAntiOn g (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (hgc.mono fun t ht => (hsub ht).1) ?_
      intro t ht
      rw [interior_Ioo] at ht
      exact (hsub ht).2
    refine ⟨-1, δ, by norm_num, hδ, fun t ht => ?_⟩
    have hmem : t₀ + -1 * t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
      ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
    have hmem₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
      ⟨by linarith only [hδ], by linarith only [hδ]⟩
    have hle := hanti.le_iff_ge hmem₀ hmem
    rw [h0] at hle
    rw [hle]
    constructor <;> intro h <;> linarith only [h]
  · have hset : Metric.ball t₀ ε ∩ deriv g ⁻¹' Ioi 0 ∈ 𝓝 t₀ :=
      (hdc.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi).mem_nhds
        ⟨Metric.mem_ball_self hε, hpos⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hset
    have hsub : Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ Metric.ball t₀ ε ∩ deriv g ⁻¹' Ioi 0 := by
      intro t ht
      exact hδsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith only [ht.1, ht.2])
    have hmono : StrictMonoOn g (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hgc.mono fun t ht => (hsub ht).1) ?_
      intro t ht
      rw [interior_Ioo] at ht
      exact (hsub ht).2
    refine ⟨1, δ, by norm_num, hδ, fun t ht => ?_⟩
    have hmem : t₀ + 1 * t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hmem₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
      ⟨by linarith only [hδ], by linarith only [hδ]⟩
    have hle := hmono.le_iff_le hmem₀ hmem
    rw [h0] at hle
    rw [hle]
    constructor <;> intro h <;> linarith only [h]

end DifferentialGeometry.Analysis

end

open Filter Set SignType
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem HasDerivAt.exists_forall_neg_left_pos_right
    {φ : ℝ → ℝ} {d s : ℝ} (h : HasDerivAt φ d s) (hd : 0 < d) (hs : φ s = 0) :
    ∃ δ > 0, (∀ s' ∈ Set.Ioo (s - δ) s, φ s' < 0) ∧
      (∀ s' ∈ Set.Ioo s (s + δ), 0 < φ s') := by
  have hderiv : deriv φ s = d := h.deriv
  have hsign :
      ∀ᶠ x in 𝓝 s, sign (φ x) = sign (x - s) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos
      (f := φ) (x₀ := s) (by simpa [hderiv] using hd) hs
  obtain ⟨l, u, hsu, hsub⟩ := hsign.exists_Ioo_subset
  refine ⟨min (s - l) (u - s),
    lt_min (sub_pos.mpr hsu.1) (sub_pos.mpr hsu.2), ?_, ?_⟩
  · intro x hx
    have hxmem : x ∈ Set.Ioo l u := by
      constructor
      · have hδ : min (s - l) (u - s) ≤ s - l := min_le_left _ _
        linarith [hx.1]
      · exact lt_trans hx.2 hsu.2
    have hxneg : sign (x - s) = -1 := by
      rw [sign_eq_neg_one_iff]
      exact sub_neg.mpr hx.2
    have hphi : sign (φ x) = -1 := by
      simpa [hxneg] using hsub hxmem
    exact sign_eq_neg_one_iff.mp hphi
  · intro x hx
    have hxmem : x ∈ Set.Ioo l u := by
      constructor
      · exact lt_trans hsu.1 hx.1
      · have hδ : min (s - l) (u - s) ≤ u - s := min_le_right _ _
        linarith [hx.2]
    have hxpos : sign (x - s) = 1 := by
      rw [sign_eq_one_iff]
      exact sub_pos.mpr hx.1
    have hphi : sign (φ x) = 1 := by
      simpa [hxpos] using hsub hxmem
    exact sign_eq_one_iff.mp hphi

theorem exists_sign_halfline {g : ℝ → ℝ} {t₀ : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (ht₀ : t₀ ∈ U) (hg : ContDiffOn ℝ 1 g U) (h0 : g t₀ = 0) (hne : deriv g t₀ ≠ 0) :
    ∃ σ δ : ℝ, σ * σ = 1 ∧ 0 < δ ∧ Ioo (t₀ - δ) (t₀ + δ) ⊆ U ∧
      ∀ t ∈ Ioo (-δ) δ, (0 ≤ g (t₀ + σ * t) ↔ 0 ≤ t) := by
  obtain ⟨σ, δ, hσ, hδ, hsign⟩ :=
    exists_sign_halfline_of_simple_zero (hg.contDiffAt (hU.mem_nhds ht₀)) h0 hne
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ht₀)
  refine ⟨σ, min δ ε, hσ, lt_min hδ hε, ?_, ?_⟩
  · intro t ht
    exact hεU (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [min_le_right δ ε, ht.1, ht.2])
  · intro t ht
    exact hsign t ⟨lt_of_le_of_lt (neg_le_neg (min_le_left δ ε)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left δ ε)⟩

theorem exists_isolated_zero {h : ℝ → ℝ} {t₀ : ℝ} (hh : DifferentiableAt ℝ h t₀)
    (hne : deriv h t₀ ≠ 0) :
    ∃ O : Set ℝ, IsOpen O ∧ t₀ ∈ O ∧ ∀ t ∈ O, h t = h t₀ → t = t₀ := by
  have hev := hh.hasDerivAt.eventually_ne (c := h t₀) hne
  obtain ⟨O, hO, ho, hsub⟩ := mem_nhdsWithin.mp hev
  refine ⟨O, hO, ho, fun t ht hht => ?_⟩
  by_contra hne'
  exact hsub ⟨ht, hne'⟩ hht

end DifferentialGeometry.Analysis
