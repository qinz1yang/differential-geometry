module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section


namespace DifferentialGeometry.Analysis

theorem variation_le_of_curvatureFlux {B C D F Err S A Mv : ℝ}
    (hMv : Mv = -2 * B - C) (hcurv : 2 * Real.pi ≤ B + D)
    (hflux : -Err ≤ F - D) (hscal : S * A ≤ C) :
    (1 / 2 : ℝ) * Mv - F ≤ -2 * Real.pi - S * A / 2 + Err := by
  rw [hMv]
  linarith

theorem two_max_le_sep {r Qb x : ℝ} (hr : 0 < r) (hQb : 0 ≤ Qb) (hx : 1 ≤ x) :
    2 * max (3 / r ^ 2) (2 * (Qb * x)) ≤ (2 * (3 / r ^ 2) + 4 * Qb) * x := by
  have ha : 0 < 3 / r ^ 2 := by positivity
  have h1 : 0 ≤ 3 / r ^ 2 * (x - 1) := mul_nonneg ha.le (by linarith)
  have h2 : 0 ≤ Qb * x := mul_nonneg hQb (by linarith)
  rcases le_total (3 / r ^ 2) (2 * (Qb * x)) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

theorem two_max_le {a C x : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hx : 1 ≤ x) :
    2 * max a (C * x) ≤ (2 * a + 2 * C) * x := by
  rcases le_total a (C * x) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

theorem sq_le_half_of_le {c r : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ r / Real.sqrt 2) :
    c ^ 2 ≤ r ^ 2 / 2 := by
  have h := pow_le_pow_left₀ hc0 hc 2
  rwa [div_pow, Real.sq_sqrt (by norm_num)] at h

theorem buffer_time_mono {tf s θ θ' Q : ℝ} (hQ : 0 < Q) (hθ' : θ' ≤ θ)
    (h : tf ≤ s - θ / Q) : tf ≤ s - θ' / Q := by
  have := div_le_div_of_nonneg_right hθ' hQ.le
  linarith

theorem rescale_left_lt_iff {μ T r b : ℝ} (hμ : 0 < μ) :
    T / μ - (r / Real.sqrt μ) ^ 2 < b / μ ↔ T - r ^ 2 < b := by
  rw [div_pow, Real.sq_sqrt hμ.le, ← sub_div]
  exact div_lt_div_iff_of_pos_right hμ

theorem chain_combine {x1 x2 x3 t b s η : ℝ} (ht : 0 < t) (htb : t ≤ b) (hbs : b ≤ s)
    (h1 : x1 / t ≤ (b / t) ^ η * (x2 / b) ∧ x2 / b ≤ (b / t) ^ η * (x1 / t))
    (h2 : x2 / b ≤ (s / b) ^ η * (x3 / s) ∧ x3 / s ≤ (s / b) ^ η * (x2 / b)) :
    x1 / t ≤ (s / t) ^ η * (x3 / s) ∧ x3 / s ≤ (s / t) ^ η * (x1 / t) := by
  have hb : 0 < b := ht.trans_le htb
  have hs : 0 < s := hb.trans_le hbs
  have hA : 0 ≤ (b / t) ^ η := (Real.rpow_pos_of_pos (div_pos hb ht) _).le
  have hB : 0 ≤ (s / b) ^ η := (Real.rpow_pos_of_pos (div_pos hs hb) _).le
  have hAB : (b / t) ^ η * (s / b) ^ η = (s / t) ^ η := by
    rw [← Real.mul_rpow (div_pos hb ht).le (div_pos hs hb).le]
    congr 1
    field_simp
  constructor
  · calc x1 / t ≤ (b / t) ^ η * (x2 / b) := h1.1
      _ ≤ (b / t) ^ η * ((s / b) ^ η * (x3 / s)) := mul_le_mul_of_nonneg_left h2.1 hA
      _ = (s / t) ^ η * (x3 / s) := by rw [← hAB]; ring
  · calc x3 / s ≤ (s / b) ^ η * (x2 / b) := h2.2
      _ ≤ (s / b) ^ η * ((b / t) ^ η * (x1 / t)) := mul_le_mul_of_nonneg_left h1.2 hB
      _ = (s / t) ^ η * (x1 / t) := by rw [← hAB]; ring

end DifferentialGeometry.Analysis
