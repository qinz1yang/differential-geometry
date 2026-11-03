module

public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem norm_inv_smul_sub_le_of_linear_perturbation
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u : H →L[ℝ] W) (hu : ‖u‖ ≤ 1) {F E : H} {η : W} {R ρ c : ℝ}
    (hR : 0 < R) (huF : u F = R • η) (hE : ‖E - F‖ < c * ρ)
    (hρ : ρ ≤ 5 * R / 4) (hc0 : 0 ≤ c)
    (hc : c * (5 / 4) < 1 / 800) :
    ‖R⁻¹ • u E - η‖ < 1 / 800 := by
  have hρR : c * ρ ≤ c * (5 * R / 4) := mul_le_mul_of_nonneg_left hρ hc0
  have hcR : c * (5 * R / 4) = (c * (5 / 4)) * R := by ring
  have hlt : c * ρ < R / 800 := by
    rw [hcR] at hρR
    have h := mul_lt_mul_of_pos_right hc hR
    linarith
  have hd : ‖E - F‖ < R / 800 := lt_trans hE hlt
  have huE : ‖u E - R • η‖ ≤ ‖E - F‖ := by
    rw [← huF, ← map_sub]
    exact (u.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  have h : R⁻¹ • u E - η = R⁻¹ • (u E - R • η) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have h1 : R⁻¹ * ‖u E - R • η‖ ≤ R⁻¹ * ‖E - F‖ :=
    mul_le_mul_of_nonneg_left huE (inv_pos.mpr hR).le
  have h2 : R⁻¹ * ‖E - F‖ < R⁻¹ * (R / 800) :=
    mul_lt_mul_of_pos_left hd (inv_pos.mpr hR)
  have h3 : R⁻¹ * (R / 800) = 1 / 800 := by field_simp
  linarith

end DifferentialGeometry.Analysis
