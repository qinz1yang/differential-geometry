module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

variable {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem marker_ratio_bounds_of_perturbation (u : H →L[ℝ] W) (v : H →L[ℝ] ℝ)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) {F E : H} {η : W} {R ρ c ℓ : ℝ}
    (hR : 0 < R) (hℓ : 1 ≤ ℓ) (hc : c < 1 / 100) (huF : u F = R • η)
    (hvF : v F = R) (hη : ‖η‖ ≤ 7 / 2 * ℓ) (hE : ‖E - F‖ < c * ρ)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 5 * R / 4) :
    9 / 10 * R < v E ∧ ‖u E‖ < 4 * ℓ * v E := by
  have hc0 : 0 < c := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hρ0.le
    linarith [norm_nonneg (E - F)]
  have hd : ‖E - F‖ < R / 80 := by
    have h1 : c * ρ ≤ c * (5 * R / 4) := mul_le_mul_of_nonneg_left hρ hc0.le
    have h2 : c * (5 * R / 4) < 1 / 100 * (5 * R / 4) :=
      mul_lt_mul_of_pos_right hc (by linarith)
    linarith
  have hvE : |v E - R| ≤ ‖E - F‖ := by
    rw [← hvF, ← map_sub, ← Real.norm_eq_abs]
    exact (v.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have huE : ‖u E - R • η‖ ≤ ‖E - F‖ := by
    rw [← huF, ← map_sub]
    exact (u.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  have hv1 : R - ‖E - F‖ ≤ v E := by linarith [neg_abs_le (v E - R)]
  have hu1 : ‖u E‖ ≤ R * (7 / 2 * ℓ) + ‖E - F‖ := by
    have h := norm_le_insert' (u E) (R • η)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h
    have h' : R * ‖η‖ ≤ R * (7 / 2 * ℓ) := mul_le_mul_of_nonneg_left hη hR.le
    linarith
  have hkey : ‖E - F‖ * (1 + 4 * ℓ) < ℓ * R / 2 := by
    have h1 : ‖E - F‖ * (1 + 4 * ℓ) ≤ ‖E - F‖ * (5 * ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have h2 : ‖E - F‖ * (5 * ℓ) < R / 80 * (5 * ℓ) :=
      mul_lt_mul_of_pos_right hd (by linarith)
    nlinarith
  refine ⟨by linarith, ?_⟩
  have h4 : 4 * ℓ * (R - ‖E - F‖) ≤ 4 * ℓ * v E :=
    mul_le_mul_of_nonneg_left hv1 (by linarith)
  nlinarith

theorem norm_sub_smul_le_of_inv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ e N : ℝ} (hρ : 0 < ρ) (D T : F) (h : ‖ρ⁻¹ • D - T‖ ≤ e * (ρ⁻¹ * N)) :
    ‖D - ρ • T‖ ≤ e * N := by
  have hsplit : D - ρ • T = ρ • (ρ⁻¹ • D - T) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  rw [hsplit, norm_smul, Real.norm_of_nonneg hρ.le]
  calc ρ * ‖ρ⁻¹ • D - T‖ ≤ ρ * (e * (ρ⁻¹ * N)) := mul_le_mul_of_nonneg_left h hρ.le
    _ = e * N := by field_simp

end DifferentialGeometry.Analysis
