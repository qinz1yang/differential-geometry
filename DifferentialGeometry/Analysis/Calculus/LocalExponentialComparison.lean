module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Analysis

theorem continuousOn_of_local_exp_comparison (A : ℝ → ℝ) (T : ℝ)
    (h : ∀ t₀, T ≤ t₀ → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t, T ≤ t → |t - t₀| < δ →
      A t ≤ Real.exp ε * A t₀ ∧ A t₀ ≤ Real.exp ε * A t) :
    ContinuousOn A (Ici T) := by
  have key : ∀ (t₀ : ℝ), T ≤ t₀ → ∀ (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝[Ici T] t₀, A t ≤ Real.exp ε * A t₀ ∧ A t₀ ≤ Real.exp ε * A t := by
    intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, hδ'⟩ := h t₀ ht₀ ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t hdist ht => ?_⟩
    rw [Real.dist_eq] at hdist
    exact hδ' t ht hdist
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    have hlim : Tendsto (fun ε : ℝ => Real.exp (-ε) * A t₀) (𝓝 0) (𝓝 (A t₀)) := by
      have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε)) (𝓝 0) (𝓝 1) := by
        have := (Real.continuous_exp.comp continuous_neg).tendsto 0
        simpa [Function.comp_def] using this
      simpa using h1.mul_const (A t₀)
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), a < Real.exp (-ε) * A t₀ :=
      hlim.eventually (lt_mem_nhds ha)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    have hε : 0 < δ / 2 := half_pos hδ
    have hεa : a < Real.exp (-(δ / 2)) * A t₀ := by
      apply hδ'
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact half_lt_self hδ
    refine (key t₀ ht₀ (δ / 2) hε).mono fun t ht => lt_of_lt_of_le hεa ?_
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact ht.2
  · intro b hb
    have hlim : Tendsto (fun ε : ℝ => Real.exp ε * A t₀) (𝓝 0) (𝓝 (A t₀)) := by
      have h1 : Tendsto (fun ε : ℝ => Real.exp ε) (𝓝 0) (𝓝 1) := by
        have := Real.continuous_exp.tendsto 0
        simpa using this
      simpa using h1.mul_const (A t₀)
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), Real.exp ε * A t₀ < b :=
      hlim.eventually (gt_mem_nhds hb)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    have hε : 0 < δ / 2 := half_pos hδ
    have hεb : Real.exp (δ / 2) * A t₀ < b := by
      apply hδ'
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact half_lt_self hδ
    exact (key t₀ ht₀ (δ / 2) hε).mono fun t ht => lt_of_le_of_lt ht.1 hεb

end DifferentialGeometry.Analysis
