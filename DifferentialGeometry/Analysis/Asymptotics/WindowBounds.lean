module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Filter

namespace DifferentialGeometry.Analysis

theorem eventually_sub_const_div_le_of_tendsto_atTop
    {a u R : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hR : Tendsto R atTop atTop) (ha : ∀ n, a n = u n - r ^ 2) :
    ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, a n ≤ u n - c / R n := by
  intro c hc
  have hr2 : 0 < r ^ 2 := by positivity
  filter_upwards [hR.eventually_ge_atTop (c / r ^ 2), hR.eventually_gt_atTop 0] with n hge hn
  have hle : c / R n ≤ r ^ 2 := by
    rw [div_le_iff₀ hn]
    rw [div_le_iff₀ hr2] at hge
    nlinarith
  rw [ha n]
  linarith

end Analysis

end DifferentialGeometry
