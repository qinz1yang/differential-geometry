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

end DifferentialGeometry.MetricGeometry
