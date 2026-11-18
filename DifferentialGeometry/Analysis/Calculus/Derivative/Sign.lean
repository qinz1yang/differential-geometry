module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.DerivativeTest
public import DifferentialGeometry.Analysis.Calculus.Derivative.SignChange

@[expose] public section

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
