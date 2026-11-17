module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem le_of_two_mul_div_one_add_sq_le {r M : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hM1 : M < 1)
    (h : 2 * r / (1 + r ^ 2) ≤ 2 * M / (1 + M ^ 2)) : r ≤ M := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  by_contra hc
  push Not at hc
  have : 0 < (r - M) * (1 - r * M) := mul_pos (by linarith) (by nlinarith only [hr, hr1, hM1, hc])
  nlinarith only [h, this]

theorem two_mul_div_one_add_sq_mono {t M : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) (hM1 : M ≤ 1) :
    2 * t / (1 + t ^ 2) ≤ 2 * M / (1 + M ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (M - t) * (1 - t * M) := mul_nonneg (by linarith) (by nlinarith only [ht, htM, hM1])
  nlinarith only [this]

end DifferentialGeometry.Analysis
