module

public import DifferentialGeometry.Analysis.Calculus.GraphCoverage

@[expose] public section

set_option autoImplicit false
open Set Metric

namespace DifferentialGeometry.MetricGeometry

variable {M E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem marker_localization_lt {R ℓ A : ℝ} (hR0 : 0 ≤ R) (hR : R < 1 / 100) (hℓ : 1 ≤ ℓ)
    (hA : A ≤ 7 * ℓ) : (1 + A) * R / (1 - R) < ℓ / 10 := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem test_radius_lt_of_parameters {σ Γ r : ℝ} (hΓ : 0 < Γ) (hS : σ < Γ / 200)
    (hr : r ≤ 5 * σ / 4) : r / Γ < 1 / 100 := by
  rw [div_lt_iff₀ hΓ]
  linarith

theorem coverage_budget_lt_half {σ Γ C e r : ℝ} (hΓ : 0 < Γ) (hS : 0 < σ) (hC : 0 < C)
    (hSC : C * σ < Γ ^ 3 / 100) (he : e < Γ * σ / 100) (hrlow : σ / 2 ≤ r) (hrhigh : r ≤ 2 * σ) :
    3 * (2 * e + C * (r / Γ) ^ 2 / 2) < Γ / 2 * r := by
  have hr : 0 < r := by linarith
  set t := r / Γ with ht
  have htr : t * Γ = r := by rw [ht]; field_simp
  have ht0 : 0 < t := div_pos hr hΓ
  have h1 : 6 * e < 12 / 100 * (Γ * r) := by nlinarith
  have h2 : C * t ^ 2 * Γ ^ 2 = C * r ^ 2 := by rw [← htr]; ring
  have h3 : C * r ^ 2 ≤ 2 * (C * σ) * r := by
    have := mul_le_mul_of_nonneg_left hrhigh (mul_nonneg hC.le hr.le)
    nlinarith
  have h4 : 2 * (C * σ) * r < 2 * (Γ ^ 3 / 100) * r := by nlinarith
  have hΓ2 : 0 < Γ ^ 2 := by positivity
  have h5 : C * t ^ 2 < 2 / 100 * Γ * r := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (le_of_not_gt hcon) hΓ2.le
    nlinarith
  nlinarith

theorem scaled_radius_bounds {sg ri rs Γ : ℝ} (hsg : 0 ≤ sg) (hri : 0 < ri) (hΓ : 0 < Γ)
    (h1 : 3 * ri / 4 ≤ rs) (h2 : rs ≤ 5 * ri / 4) :
    3 * sg / 4 ≤ sg * rs / ri ∧ sg * rs / ri ≤ 5 * sg / 4 ∧
      ri * (sg * rs / ri / Γ) = sg * rs / Γ ∧ ri * (Γ * (sg * rs / ri)) = Γ * (sg * rs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hri]
    nlinarith
  · rw [div_le_iff₀ hri]
    nlinarith
  · field_simp
  · field_simp

theorem scaled_parameter_bounds {Γ sg eg C rh : ℝ} (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg)
    (hsgΓ : sg < Γ / 200) (hC : 0 < C) (hsgC : sg < Γ ^ 3 / (100 * C))
    (hegΓ : eg < Γ * sg / 100) (hrlo : 3 * sg / 4 ≤ rh) (hrhi : rh ≤ 5 * sg / 4) :
    0 < rh / Γ ∧ rh / Γ < 1 / 100 ∧ 0 < 1 - Γ ^ 2 / 2 ∧ 1 - Γ ^ 2 / 2 < 1 ∧
      0 < (1 - Γ ^ 2 / 2) * (rh / Γ) ∧ (1 - Γ ^ 2 / 2) * (rh / Γ) < 1 / 100 ∧
      3 * (2 * eg + C * (rh / Γ) ^ 2 / 2) < Γ * rh / 2 ∧
      3 * (2 * eg + C * ((1 - Γ ^ 2 / 2) * (rh / Γ)) ^ 2 / 2) < Γ * rh / 2 ∧
      (1 - (1 - Γ ^ 2 / 2)) * (rh / Γ) ≤ Γ * rh / 2 := by
  have hRh : rh / Γ < 1 / 100 := test_radius_lt_of_parameters hΓ hsgΓ hrhi
  have hRh0 : 0 < rh / Γ := div_pos (by linarith only [hsg, hrlo]) hΓ
  have hSC : C * sg < Γ ^ 3 / 100 := by
    rw [lt_div_iff₀ (by positivity)] at hsgC
    nlinarith only [hsgC]
  have hbud := coverage_budget_lt_half hΓ hsg hC hSC hegΓ (by linarith) (by linarith) (r := rh)
  have ht0 : 0 < 1 - Γ ^ 2 / 2 := by nlinarith only [hΓ, hΓ1]
  have ht1 : 1 - Γ ^ 2 / 2 < 1 := by nlinarith only [hΓ]
  have hsq : ((1 - Γ ^ 2 / 2) * (rh / Γ)) ^ 2 ≤ (rh / Γ) ^ 2 := by
    rw [mul_pow]
    have h1 : (1 - Γ ^ 2 / 2) ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    have h2 := sq_nonneg (rh / Γ)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 h2
  have hslack : Γ ^ 2 / 2 * (rh / Γ) = Γ * rh / 2 := by field_simp
  refine ⟨hRh0, hRh, ht0, ht1, mul_pos ht0 hRh0, ?_, by linarith only [hbud], ?_, ?_⟩
  · exact (mul_lt_mul_of_pos_right ht1 hRh0).trans (by simpa only [one_mul] using hRh)
  · have hsqC := mul_le_mul_of_nonneg_left hsq hC.le
    linarith only [hbud, hsqC]
  · rw [sub_sub_cancel]
    exact hslack.le

end DifferentialGeometry.MetricGeometry
