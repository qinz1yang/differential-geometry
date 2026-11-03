module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

theorem profile_sq_le_of_delta_sq_mul_lt {ρ δ : ℝ → ℝ}
    (hρ : ∀ t, 0 ≤ t → 0 < ρ t) (hδ : ∀ t, 0 ≤ t → 0 < δ t)
    (hanti : AntitoneOn ρ (Ici 0)) {c : ℝ} (hc : 0 < c)
    (hacc : ∀ u, 0 ≤ u → δ u ^ 2 * ρ u < ρ (2 * u) / (c * u + 1)) :
    ∀ t' t, 0 < t' → t' ≤ t → t ≤ 2 * t' →
      2 * (c * t) * δ t' ^ 4 * ρ t' ^ 2 ≤ ρ t ^ 2 := by
  intro t' t ht' ht't htt'
  have ht0 : 0 ≤ t := ht'.le.trans ht't
  have hd : 0 < c * t' + 1 := by positivity
  have hρ' := hρ t' ht'.le
  have hδ' := hδ t' ht'.le
  have hρ2 : ρ (2 * t') ≤ ρ t :=
    hanti (mem_Ici.mpr ht0) (mem_Ici.mpr (by linarith)) htt'
  set A := δ t' ^ 2 * ρ t' with hA
  have hApos : 0 < A := by positivity
  have hAd : A * (c * t' + 1) ≤ ρ t := by
    have h1 := hacc t' ht'.le
    have h2 : A < ρ t / (c * t' + 1) :=
      h1.trans_le (div_le_div_of_nonneg_right hρ2 hd.le)
    rw [lt_div_iff₀ hd] at h2
    exact h2.le
  have hsq : (A * (c * t' + 1)) ^ 2 ≤ ρ t ^ 2 :=
    pow_le_pow_left₀ (by positivity) hAd 2
  have hct : 2 * (c * t) ≤ (c * t' + 1) ^ 2 := by
    have h1 : c * t ≤ 2 * (c * t') := by nlinarith
    nlinarith [sq_nonneg (c * t' - 1)]
  calc 2 * (c * t) * δ t' ^ 4 * ρ t' ^ 2 = 2 * (c * t) * A ^ 2 := by
        rw [hA]
        ring
    _ ≤ (c * t' + 1) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_right hct (sq_nonneg _)
    _ = (A * (c * t' + 1)) ^ 2 := by ring
    _ ≤ _ := hsq

theorem mul_max_inv_sq_le_max_mul_inv_sq {ρ : ℝ → ℝ}
    (hρ : ∀ t, 0 ≤ t → 0 < ρ t) (hanti : AntitoneOn ρ (Ici 0))
    {N t : ℝ} (ht : 0 ≤ t) (hN : 0 ≤ N) :
    N * max N (ρ t ^ 2)⁻¹ ≤ max N (N ^ 2 * ρ 0 ^ 2) * (ρ t ^ 2)⁻¹ := by
  have hrt := hρ t ht
  have hnr := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hsq := pow_le_pow_left₀ hrt.le hnr 2
  rw [mul_max_of_nonneg _ _ hN]
  refine max_le ?_ ?_
  · rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos hrt)).mpr
    calc N * N * ρ t ^ 2 = N ^ 2 * ρ t ^ 2 := by ring
      _ ≤ N ^ 2 * ρ 0 ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg N)
      _ ≤ max N (N ^ 2 * ρ 0 ^ 2) := le_max_right _ _
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (sq_nonneg _))

theorem le_mul_of_recent_window {ρ : ℝ → ℝ} (hanti : AntitoneOn ρ (Ici 0))
    {f η Tr s T : ℝ} (hη : 0 ≤ η) (hT : 0 ≤ T) (hTr : Tr ≤ T) (hlate : T ≤ 2 * s)
    (hrec : ∀ t, Tr ≤ t → s ∈ Icc (t / 2) t → f ≤ η * ρ t) :
    f ≤ η * ρ T := by
  rcases le_or_gt s T with hle | hlt
  · exact hrec T hTr ⟨by linarith, hle⟩
  · have hs0 : 0 ≤ s := hT.trans hlt.le
    refine (hrec s (hTr.trans hlt.le) ⟨by linarith, le_rfl⟩).trans ?_
    exact mul_le_mul_of_nonneg_left
      (hanti (mem_Ici.mpr hT) (mem_Ici.mpr hs0) hlt.le) hη

theorem mul_inv_sq_le_of_profile_bound {ρ δ : ℝ → ℝ} {c T N S ti : ℝ}
    (hρT : 0 < ρ T) (hρi : 0 < ρ ti) (hδi : 0 < δ ti)
    (hanti : AntitoneOn ρ (Ici 0))
    (hc : 0 < c) (hT : 0 < T) (hti : 0 < ti) (hTti : T ≤ 2 * ti)
    (hN : N ≤ c * T)
    (hPC : ∀ t' t : ℝ, 0 < t' → t' ≤ t → t ≤ 2 * t' →
      2 * (c * t) * δ t' ^ 4 * ρ t' ^ 2 ≤ ρ t ^ 2)
    (hS : (2 * (δ ti ^ 2 * ρ ti) ^ 2)⁻¹ ≤ S) :
    N * (ρ T ^ 2)⁻¹ ≤ S := by
  set a := δ ti with ha
  set ρi := ρ ti with hρidef
  have hkey : (c * T) * (2 * (a ^ 2 * ρi) ^ 2) ≤ ρ T ^ 2 := by
    rcases le_or_gt ti T with htT | htT
    · have h := hPC ti T hti htT hTti
      calc (c * T) * (2 * (a ^ 2 * ρi) ^ 2) = 2 * (c * T) * a ^ 4 * ρi ^ 2 := by ring
        _ ≤ _ := h
    · have h := hPC ti ti hti le_rfl (by linarith)
      have hρle : ρi ≤ ρ T :=
        hanti (mem_Ici.mpr hT.le) (mem_Ici.mpr hti.le) htT.le
      have hsq : ρi ^ 2 ≤ ρ T ^ 2 := pow_le_pow_left₀ hρi.le hρle 2
      have hcT : c * T ≤ c * ti := mul_le_mul_of_nonneg_left htT.le hc.le
      calc (c * T) * (2 * (a ^ 2 * ρi) ^ 2) ≤ (c * ti) * (2 * (a ^ 2 * ρi) ^ 2) :=
            mul_le_mul_of_nonneg_right hcT (by positivity)
        _ = 2 * (c * ti) * a ^ 4 * ρi ^ 2 := by ring
        _ ≤ ρi ^ 2 := h
        _ ≤ _ := hsq
  have hN' : N * (2 * (a ^ 2 * ρi) ^ 2) ≤ ρ T ^ 2 := by
    rcases le_or_gt 0 N with hN0 | hN0
    · exact (mul_le_mul_of_nonneg_right hN (by positivity)).trans hkey
    · have : N * (2 * (a ^ 2 * ρi) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hN0.le (by positivity)
      linarith [sq_nonneg (ρ T)]
  have hApos : 0 < 2 * (a ^ 2 * ρi) ^ 2 := by positivity
  have h1 : N * (ρ T ^ 2)⁻¹ ≤ (2 * (a ^ 2 * ρi) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hρT 2), inv_mul_eq_div, le_div_iff₀ hApos]
    exact hN'
  exact h1.trans hS

end DifferentialGeometry.Analysis
