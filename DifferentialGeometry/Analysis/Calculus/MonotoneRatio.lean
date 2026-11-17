module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds
public import DifferentialGeometry.Analysis.Order.MonotoneBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem le_mul_of_antitoneOn_div_of_eventually_le
    {f g : ℝ → ℝ} {N b : ℝ}
    (hg : ∀ t ∈ Ioo (0 : ℝ) b, 0 < g t)
    (hanti : AntitoneOn (fun t => f t / g t) (Ioo (0 : ℝ) b))
    (hcap : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t / g t ≤ N) :
    ∀ t ∈ Ioo (0 : ℝ) b, f t ≤ N * g t := by
  intro t ht
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      f s / g s ≤ N ∧ s ∈ Ioo (0 : ℝ) t := by
    filter_upwards [hcap, Ioo_mem_nhdsGT ht.1] with s hsN hsIoo
    exact ⟨hsN, hsIoo⟩
  obtain ⟨s, hsN, hs⟩ := hev.exists
  have hsb : s ∈ Ioo (0 : ℝ) b := ⟨hs.1, hs.2.trans ht.2⟩
  have hRt : f t / g t ≤ N :=
    le_trans (hanti hsb ht hs.2.le) hsN
  have hgt : 0 < g t := hg t ht
  rwa [div_le_iff₀ hgt] at hRt

theorem le_of_antitoneOn_div_of_tendsto_one
    {j f : ℝ → ℝ} {b : ℝ}
    (hf : ∀ t ∈ Ioo (0 : ℝ) b, 0 < f t)
    (hanti : AntitoneOn (fun t => j t / f t) (Ioo (0 : ℝ) b))
    (hlim : Tendsto (fun t => j t / f t) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    ∀ t ∈ Ioo (0 : ℝ) b, j t ≤ f t := by
  intro t ht
  have hpos : 0 < f t := hf t ht
  have hRatioLE : j t / f t ≤ 1 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), j t / f t ≤ j s / f s := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hsb : s ∈ Ioo (0 : ℝ) b := ⟨hs.1, hs.2.trans ht.2⟩
      exact hanti hsb ht hs.2.le
    exact ge_of_tendsto hlim hev
  rwa [div_le_one hpos] at hRatioLE

theorem ceil_of_ratio {ρ : ℝ → ℝ} (hρ : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {τ₀ Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hratio : ∀ t' t : ℝ, 0 ≤ t' → t' ≤ t → t ≤ t' + τ₀ → ρ t' ≤ Λ * ρ t)
    {σ T Q : ℝ} (hσ : 0 ≤ σ) (hT : T ≤ σ + τ₀) (hQ : Λ ^ 2 * (ρ σ ^ 2)⁻¹ ≤ Q) :
    ∀ t : ℝ, 0 ≤ t → t ≤ T → (ρ t ^ 2)⁻¹ ≤ Q := by
  intro t ht0 htT
  have hbound := DifferentialGeometry.Analysis.Order.inv_sq_le_of_antitoneOn_of_ratio
    (ρ := ρ) hpos hσ hΛ (fun t ht0 htσ => hρ ht0 hσ htσ)
    (fun t hσt htτ => hratio σ t hσ hσt htτ) t ht0 (htT.trans hT)
  exact hbound.trans hQ

theorem inv_mul_sq_le_of_antitoneOn_of_ratio_window {ρ : ℝ → ℝ} (hρ : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {τ₀ Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hratio : ∀ t' t : ℝ, 0 ≤ t' → t' ≤ t → t ≤ t' + τ₀ → ρ t' ≤ Λ * ρ t)
    {H Tno σo r Q : ℝ} (hσo : 0 ≤ σo) (hH0 : 0 ≤ H) (hind : H ≤ Tno + 1)
    (hsel : Tno - σo ≤ r ^ 2 / 2) (hτ : 1 + r ^ 2 / 2 ≤ τ₀) (hQ : Λ ^ 2 * (ρ σo ^ 2)⁻¹ ≤ Q) :
    (ρ H ^ 2)⁻¹ ≤ Q := by
  have hT : H ≤ σo + τ₀ := by linarith
  exact ceil_of_ratio hρ hpos hΛ hratio hσo hT hQ H hH0 le_rfl

theorem inv_mul_sq_le_of_antitoneOn_of_ratio_unit_window {ρ : ℝ → ℝ} (hρ : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {τ₀ Λ : ℝ} (hτ₀ : 2 ≤ τ₀) (hΛ : 1 ≤ Λ)
    (hratio : ∀ t' t : ℝ, 0 ≤ t' → t' ≤ t → t ≤ t' + τ₀ → ρ t' ≤ Λ * ρ t)
    {H Tno σo r Q : ℝ} (hσo : 0 ≤ σo) (hH0 : 0 ≤ H) (hind : H ≤ Tno + 1)
    (hsel : Tno - σo ≤ r ^ 2 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hQ : Λ ^ 2 * (ρ σo ^ 2)⁻¹ ≤ Q) : (ρ H ^ 2)⁻¹ ≤ Q := by
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  exact inv_mul_sq_le_of_antitoneOn_of_ratio_window hρ hpos hΛ hratio hσo hH0 hind hsel
    (by linarith) hQ

end DifferentialGeometry.Analysis

end
