module

public import DifferentialGeometry.Analysis.LinearAlgebra.Conorm
public import DifferentialGeometry.Geometry.Collapse.EdgeDisk.HeightQuotient
public import DifferentialGeometry.Analysis.Calculus.Derivative.QuotientDifference

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Collapse

theorem rim_pert_lt_half {V : Type*} [AddCommGroup V] [Module ℝ V] (Sp : Set V)
    (dη dP dρ dA ds dgq dt dT : V →ₗ[ℝ] ℝ) {ρj ρq Pq Aq sq c₃ κ Δ : ℝ} (hρj : 0 < ρj)
    (hq : 99 / 100 < ρq / ρj) (hS : |sq / ρj - ρq / ρj| ≤ κ * (ρq / ρj))
    (hB : |Aq / ρj - Pq / ρj| < c₃ * (ρq / ρj)) (ht0 : 0 ≤ Pq / ρj / (ρq / ρj))
    (ht : Pq / ρj / (ρq / ρj) < 5 * Δ) (hΔ : 1 ≤ Δ) (hκ : 0 ≤ κ) (hϑ : κ * Δ < 1 / 1000000)
    (hc₃ : c₃ < 1 / 100000)
    (hdt : ∀ W, dt W = ρq⁻¹ * dP W - Pq * (ρq ^ 2)⁻¹ * dρ W)
    (hdT : ∀ W, dT W = sq⁻¹ * dA W - Aq * (sq ^ 2)⁻¹ * ds W)
    (hds : ∀ W ∈ Sp, |ds W| ≤ κ * ρj) (hdρ : ∀ W ∈ Sp, |dρ W| ≤ κ * ρj)
    (hdA : ∀ W ∈ Sp, |dA W - dP W| < c₃ * ρj) (hdP : ∀ W ∈ Sp, |dP W| < 2 * ρj)
    (hdg : ∀ W ∈ Sp, |dgq W - dη W| < c₃) :
    ∀ W ∈ Sp, |dgq W - dη W| + |dT W - dt W| < 1 / 2 := by
  obtain ⟨hκ1, hSlow, hS98⟩ := EdgeDisk.edgeHeight_aux hq hS hΔ hκ hϑ
  have hq0 : 0 < ρq / ρj := by linarith
  have hρq : 0 < ρq := by
    have := mul_pos hq0 hρj
    rwa [div_mul_cancel₀ _ hρj.ne'] at this
  have hS0 : 0 < sq / ρj := by linarith
  have hsq : 0 < sq := by
    have := mul_pos hS0 hρj
    rwa [div_mul_cancel₀ _ hρj.ne'] at this
  have hc₃0 : 0 < c₃ := by
    have := abs_nonneg (Aq / ρj - Pq / ρj)
    nlinarith
  have hϑ0 : 0 ≤ κ * Δ := mul_nonneg hκ (by linarith)
  intro W hW
  have hk := EdgeDisk.edgeHeight_quotient_deriv_lt (V := ℝ) (p := Pq / ρj) (q := ρq / ρj)
    (S := sq / ρj) (B := Aq / ρj) (c₃ := c₃) (κ := κ) (Δ := Δ)
    (dp := dP W / ρj) (dq := dρ W / ρj) (dS := ds W / ρj) (dB := dA W / ρj) hq hS hB ht0 ht hΔ hκ
    hϑ hc₃ ?_ ?_ ?_ ?_
  · have heq : (sq / ρj)⁻¹ • (dA W / ρj - dP W / ρj) +
        ((sq / ρj)⁻¹ - (ρq / ρj)⁻¹) • (dP W / ρj) -
        (Aq / ρj / (sq / ρj) / (sq / ρj)) • (ds W / ρj) +
        (Pq / ρj / (ρq / ρj) / (ρq / ρj)) • (dρ W / ρj) = dT W - dt W := by
      rw [hdT, hdt]
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [heq, Real.norm_eq_abs] at hk
    have := hdg W hW
    linarith
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hρj, div_le_iff₀ hρj]
    exact hds W hW
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hρj, div_le_iff₀ hρj]
    exact hdρ W hW
  · rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hρj, div_lt_iff₀ hρj]
    exact hdA W hW
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hρj, div_lt_iff₀ hρj]
    exact hdP W hW

theorem homotopy_pair_surjective_of_conorm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Sp : Set V) (dη dt dgq dT dh dTθ : V →ₗ[ℝ] ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hdh : ∀ W, dh W = (1 - θ) * dη W + θ * dgq W)
    (hdTθ : ∀ W, dTθ W = (1 - θ) * dt W + θ * dT W)
    (hco : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
      ∃ W ∈ Sp, 9 / 10 < dη W * ξ 0 + dt W * ξ 1)
    (hpert : ∀ W ∈ Sp, |dgq W - dη W| + |dT W - dt W| < 1 / 2) :
    Function.Surjective (fun W => (dh W, dTθ W)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  refine DifferentialGeometry.Analysis.surjective_prod_of_conorm_perturbation Sp dη dt dh dTθ hco fun W hW => ?_
  have e1 : dh W - dη W = θ * (dgq W - dη W) := by rw [hdh]; ring
  have e2 : dTθ W - dt W = θ * (dT W - dt W) := by rw [hdTθ]; ring
  have h1 : |dh W - dη W| ≤ |dgq W - dη W| := by
    rw [e1, abs_mul, abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have h2 : |dTθ W - dt W| ≤ |dT W - dt W| := by
    rw [e2, abs_mul, abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have h3 := hpert W hW
  linarith

end DifferentialGeometry.Geometry.Collapse

open Set

namespace DifferentialGeometry.Geometry.Collapse

theorem rim_pair_surjective_kernel {V : Type*} [AddCommGroup V] [Module ℝ V] (Sp : Set V)
    (dη dP dρ dA ds dgq dt dT : V →ₗ[ℝ] ℝ) {ρj ρq Pq Aq sq c₃ κ Δ : ℝ} (hρj : 0 < ρj)
    (hq : 99 / 100 < ρq / ρj) (hS : |sq / ρj - ρq / ρj| ≤ κ * (ρq / ρj))
    (hB : |Aq / ρj - Pq / ρj| < c₃ * (ρq / ρj)) (ht0 : 0 ≤ Pq / ρj / (ρq / ρj))
    (ht : Pq / ρj / (ρq / ρj) < 5 * Δ) (hΔ : 1 ≤ Δ) (hκ : 0 ≤ κ) (hϑ : κ * Δ < 1 / 1000000)
    (hc₃ : c₃ < 1 / 100000)
    (hdt : ∀ W, dt W = ρq⁻¹ * dP W - Pq * (ρq ^ 2)⁻¹ * dρ W)
    (hdT : ∀ W, dT W = sq⁻¹ * dA W - Aq * (sq ^ 2)⁻¹ * ds W)
    (hds : ∀ W ∈ Sp, |ds W| ≤ κ * ρj) (hdρ : ∀ W ∈ Sp, |dρ W| ≤ κ * ρj)
    (hdA : ∀ W ∈ Sp, |dA W - dP W| < c₃ * ρj) (hdP : ∀ W ∈ Sp, |dP W| < 2 * ρj)
    (hdg : ∀ W ∈ Sp, |dgq W - dη W| < c₃)
    (hco : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
      ∃ W ∈ Sp, 9 / 10 < dη W * ξ 0 + dt W * ξ 1) :
    Function.Surjective (fun W => (dgq W, dT W)) := by
  obtain ⟨hκ1, hSlow, hS98⟩ := EdgeDisk.edgeHeight_aux hq hS hΔ hκ hϑ
  have hq0 : 0 < ρq / ρj := by linarith
  have hρq : 0 < ρq := by
    have := mul_pos hq0 hρj
    rwa [div_mul_cancel₀ _ hρj.ne'] at this
  have hS0 : 0 < sq / ρj := by linarith
  have hsq : 0 < sq := by
    have := mul_pos hS0 hρj
    rwa [div_mul_cancel₀ _ hρj.ne'] at this
  have hc₃0 : 0 < c₃ := by
    have := abs_nonneg (Aq / ρj - Pq / ρj)
    nlinarith
  have hϑ0 : 0 ≤ κ * Δ := mul_nonneg hκ (by linarith)
  refine DifferentialGeometry.Analysis.surjective_prod_of_conorm_perturbation Sp dη dt dgq dT hco fun W hW => ?_
  have hk := EdgeDisk.edgeHeight_quotient_deriv_lt (V := ℝ) (p := Pq / ρj) (q := ρq / ρj)
    (S := sq / ρj) (B := Aq / ρj) (c₃ := c₃) (κ := κ) (Δ := Δ)
    (dp := dP W / ρj) (dq := dρ W / ρj) (dS := ds W / ρj) (dB := dA W / ρj) hq hS hB ht0 ht hΔ hκ
    hϑ hc₃ ?_ ?_ ?_ ?_
  · have heq : (sq / ρj)⁻¹ • (dA W / ρj - dP W / ρj) +
        ((sq / ρj)⁻¹ - (ρq / ρj)⁻¹) • (dP W / ρj) -
        (Aq / ρj / (sq / ρj) / (sq / ρj)) • (ds W / ρj) +
        (Pq / ρj / (ρq / ρj) / (ρq / ρj)) • (dρ W / ρj) = dT W - dt W := by
      rw [hdT, hdt]
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [heq, Real.norm_eq_abs] at hk
    have := hdg W hW
    linarith
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hρj, div_le_iff₀ hρj]
    exact hds W hW
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hρj, div_le_iff₀ hρj]
    exact hdρ W hW
  · rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hρj, div_lt_iff₀ hρj]
    exact hdA W hW
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hρj, div_lt_iff₀ hρj]
    exact hdP W hW

theorem rim_t_bounds {ρj ρq Pq Aq sq c₃ κ Δ AF : ℝ} (hρj : 0 < ρj)
    (hq99 : 99 / 100 < ρq / ρj) (hs : |sq - ρq| ≤ κ * ρq) (hAP : AF ≤ Pq)
    (hAerr : |Aq - AF| < c₃ * ρq) (hAFeq : 3 / 10 * Δ ≤ Pq / ρq → AF = Pq) (hPnn : 0 ≤ Pq)
    (ht : Pq / ρq < 401 / 100 * Δ) (hΔ : 1 ≤ Δ) (hκ : 0 ≤ κ) (hϑ : κ * Δ < 1 / 1000000)
    (hc₃ : c₃ < 1 / 100000) (hT : Aq / sq = 4 * Δ) :
    39 / 10 * Δ < Pq / ρq ∧ Pq / ρq < 41 / 10 * Δ ∧ |Aq - Pq| < c₃ * ρq := by
  have hρq : 0 < ρq := by
    have h := mul_pos (by linarith : 0 < ρq / ρj) hρj
    rwa [div_mul_cancel₀ _ hρj.ne'] at h
  have hq0 : 0 < ρq / ρj := by linarith
  have hS : |sq / ρj - ρq / ρj| ≤ κ * (ρq / ρj) := by
    rw [← sub_div, abs_div, abs_of_pos hρj, div_le_iff₀ hρj]
    calc |sq - ρq| ≤ κ * ρq := hs
      _ = κ * (ρq / ρj) * ρj := by field_simp
  have hnorm : Pq / ρj / (ρq / ρj) = Pq / ρq := by field_simp
  have hnormT : Aq / ρj / (sq / ρj) = Aq / sq := by
    have hsq : sq ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hT
      linarith
    field_simp
  have ht0 : 0 ≤ Pq / ρq := div_nonneg hPnn hρq.le
  have hc₃0 : 0 < c₃ := by
    have h0 := abs_nonneg (Aq - AF)
    nlinarith
  have hAerr' : |Aq / ρj - AF / ρj| < c₃ * (ρq / ρj) := by
    rw [← sub_div, abs_div, abs_of_pos hρj, div_lt_iff₀ hρj]
    calc |Aq - AF| < c₃ * ρq := hAerr
      _ = c₃ * (ρq / ρj) * ρj := by field_simp
  have h3 : 3 / 10 * Δ ≤ Pq / ρq := by
    by_contra hlow
    rw [not_le] at hlow
    have hB : Aq / ρj - Pq / ρj < c₃ * (ρq / ρj) := by
      have h1 : Aq / ρj - AF / ρj < c₃ * (ρq / ρj) := (le_abs_self _).trans_lt hAerr'
      have h2 : AF / ρj ≤ Pq / ρj := div_le_div_of_nonneg_right hAP hρj.le
      linarith
    have hl := EdgeDisk.edgeHeight_low_band_lt (p := Pq / ρj) (q := ρq / ρj) (S := sq / ρj)
      (B := Aq / ρj) (c₃ := c₃) (κ := κ) (Δ := Δ) hq99 hS hB (by rw [hnorm]; exact hlow) hΔ hκ
      hϑ hc₃
    rw [hnormT, hT] at hl
    linarith
  have hAF := hAFeq h3
  rw [hAF] at hAerr
  have hB : |Aq / ρj - Pq / ρj| < c₃ * (ρq / ρj) := by
    rw [hAF] at hAerr'
    exact hAerr'
  have hv := EdgeDisk.edgeHeight_quotient_value_lt (p := Pq / ρj) (q := ρq / ρj)
    (S := sq / ρj) (B := Aq / ρj) (c₃ := c₃) (κ := κ) (Δ := Δ) hq99 hS hB
    (by rw [hnorm]; exact ht0) (by rw [hnorm]; linarith) hΔ hκ hϑ
  rw [hnormT, hnorm, hT] at hv
  have hϑ0 : 0 ≤ κ * Δ := mul_nonneg hκ (by linarith)
  have hv' := abs_lt.mp hv
  refine ⟨?_, ?_, hAerr⟩
  · nlinarith [hv'.1, hv'.2]
  · nlinarith [hv'.1, hv'.2]

end DifferentialGeometry.Geometry.Collapse
