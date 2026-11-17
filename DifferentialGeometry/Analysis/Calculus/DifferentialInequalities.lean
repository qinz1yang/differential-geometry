module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

open Set

theorem two_mul_sq_le_card_mul_slope_add_half_of_trace_bound {R R' Q b beta n : ℝ}
    (hn : 0 ≤ n) (hRQ : R ^ 2 ≤ n * Q) (hb : |b| ≤ beta)
    (hR' : R' = 2 * Q - b / 2) :
    2 * R ^ 2 ≤ n * (R' + beta / 2) := by
  have hb' : b ≤ beta := (abs_le.mp hb).2
  have hnonneg : 0 ≤ n * (beta - b) := mul_nonneg hn (sub_nonneg.mpr hb')
  rw [hR']
  nlinarith only [hRQ, hnonneg]

theorem le_two_mul_of_abs_deriv_le_mul_sq {u : ℝ → ℝ} {B K a b : ℝ}
    (hB : 0 < B) (hK : 0 ≤ K) (hcont : ContinuousOn u (Icc a b))
    (hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ u s)
    (hder : ∀ s ∈ Ioo a b, B < u s → |deriv u s| ≤ K * u s ^ 2) (hb : u b ≤ B)
    (hlen : K * (b - a) ≤ 1 / (2 * B)) : ∀ s ∈ Icc a b, u s ≤ 2 * B := by
  intro s₁ hs₁
  by_contra hlt
  push Not at hlt
  let S := {s ∈ Icc s₁ b | u s ≤ B}
  have hsub : Icc s₁ b ⊆ Icc a b := Icc_subset_Icc_left hs₁.1
  have hSclosed : IsClosed S :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbS : b ∈ S := ⟨⟨hs₁.2, le_rfl⟩, hb⟩
  have hSne : S.Nonempty := ⟨b, hbS⟩
  have hSbdd : BddBelow S := ⟨s₁, fun s hs => hs.1.1⟩
  set c := sInf S with hc
  have hcS : c ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hs₁c : s₁ < c := by
    rcases hcS.1.1.eq_or_lt with h | h
    · rw [← h] at hcS
      linarith [hcS.2]
    · exact h
  have hgt : ∀ s ∈ Ico s₁ c, B < u s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hcS.1.2⟩, hle⟩
    exact absurd (csInf_le hSbdd hsS) (not_le.mpr hs.2)
  have hsc : Icc s₁ c ⊆ Icc a b := fun s hs => hsub ⟨hs.1, hs.2.trans hcS.1.2⟩
  have hIoo : Ioo s₁ c ⊆ Ioo a b := fun s hs =>
    ⟨hs₁.1.trans_lt hs.1, hs.2.trans_le hcS.1.2⟩
  have hge : ∀ s ∈ Icc s₁ c, B ≤ u s := by
    have hclosed : IsClosed {s ∈ Icc s₁ c | B ≤ u s} :=
      (hcont.mono hsc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hIco : Ico s₁ c ⊆ {s ∈ Icc s₁ c | B ≤ u s} :=
      fun s hs => ⟨Ico_subset_Icc_self hs, (hgt s hs).le⟩
    have hcl := hclosed.closure_subset_iff.mpr hIco
    rw [closure_Ico hs₁c.ne] at hcl
    exact fun s hs => (hcl hs).2
  have hpos : ∀ s ∈ Icc s₁ c, 0 < u s := fun s hs => hB.trans_le (hge s hs)
  have hfc : ContinuousOn (fun s => (u s)⁻¹) (Icc s₁ c) :=
    (hcont.mono hsc).inv₀ fun s hs => (hpos s hs).ne'
  have hfd : ∀ s ∈ Ioo s₁ c, HasDerivAt (fun s => (u s)⁻¹)
      (-(deriv u s) / (u s) ^ 2) s := by
    intro s hs
    exact (hdiff s (hIoo hs)).hasDerivAt.inv (hpos s (Ioo_subset_Icc_self hs)).ne'
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => (u s)⁻¹)
    (fun s => -(deriv u s) / (u s) ^ 2) hs₁c hfc hfd
  have hξpos : 0 < u ξ := hpos ξ (Ioo_subset_Icc_self hξ)
  have hbound : |-(deriv u ξ) / (u ξ) ^ 2| ≤ K := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < u ξ ^ 2),
      div_le_iff₀ (by positivity)]
    exact hder ξ (hIoo hξ) (hgt ξ (Ioo_subset_Ico_self hξ))
  have hcb : c - s₁ ≤ b - a := by linarith [hcS.1.2, hs₁.1]
  have hdiffle : (u s₁)⁻¹ ≥ (u c)⁻¹ - K * (c - s₁) := by
    have hlen' : 0 < c - s₁ := sub_pos.mpr hs₁c
    have h1 : (u c)⁻¹ - (u s₁)⁻¹ = (-(deriv u ξ) / (u ξ) ^ 2) * (c - s₁) := by
      rw [hslope]
      field_simp
    have h2 := (abs_le.mp hbound).2
    nlinarith
  have hinvc : (1 : ℝ) / B ≤ (u c)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (hpos c ⟨hs₁c.le, le_rfl⟩) hcS.2
  have hKlen : K * (c - s₁) ≤ 1 / (2 * B) :=
    (mul_le_mul_of_nonneg_left hcb hK).trans hlen
  have hfinal : 1 / (2 * B) ≤ (u s₁)⁻¹ := by
    have : 1 / B - 1 / (2 * B) = 1 / (2 * B) := by field_simp; ring
    linarith
  have hu1 : 0 < u s₁ := by linarith
  rw [one_div, inv_le_inv₀ (by positivity) hu1] at hfinal
  linarith

end DifferentialGeometry.Analysis
