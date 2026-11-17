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

end DifferentialGeometry.Analysis
