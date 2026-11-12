module

public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_pos_near_of_simple_zero {h : ℝ → ℝ} {t₀ : ℝ} (hh : DifferentiableAt ℝ h t₀)
    (hne : deriv h t₀ ≠ 0) (h0 : h t₀ = 0) {T : Set ℝ} (hT : T ∈ 𝓝 t₀) :
    ∃ t ∈ T, 0 < h t := by
  have hs := hh.hasDerivAt.tendsto_slope
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ t in 𝓝[≠] t₀, slope h t₀ t < 0 := hs (gt_mem_nhds hneg)
    have hev2 : ∀ᶠ t in 𝓝[<] t₀, slope h t₀ t < 0 ∧ t ∈ T :=
      (hev.filter_mono (nhdsLT_le_nhdsNE t₀)).and (nhdsWithin_le_nhds hT)
    obtain ⟨t, ⟨hsl, htT⟩, htlt⟩ := (hev2.and self_mem_nhdsWithin).exists
    refine ⟨t, htT, ?_⟩
    rw [slope_def_field, h0, sub_zero] at hsl
    have hd : t - t₀ < 0 := by linarith [show t < t₀ from htlt]
    exact (div_neg_iff.mp hsl).elim (fun h1 => h1.1) (fun h1 => absurd h1.2 (not_lt.mpr hd.le))
  · have hev : ∀ᶠ t in 𝓝[≠] t₀, 0 < slope h t₀ t := hs (lt_mem_nhds hpos)
    have hev2 : ∀ᶠ t in 𝓝[>] t₀, 0 < slope h t₀ t ∧ t ∈ T :=
      (hev.filter_mono (nhdsGT_le_nhdsNE t₀)).and (nhdsWithin_le_nhds hT)
    obtain ⟨t, ⟨hsl, htT⟩, htgt⟩ := (hev2.and self_mem_nhdsWithin).exists
    refine ⟨t, htT, ?_⟩
    rw [slope_def_field, h0, sub_zero] at hsl
    have hd : 0 < t - t₀ := by linarith [show t₀ < t from htgt]
    exact (div_pos_iff.mp hsl).elim (fun h1 => h1.1) (fun h1 => absurd h1.2 (not_lt.mpr hd.le))

end DifferentialGeometry.Analysis
