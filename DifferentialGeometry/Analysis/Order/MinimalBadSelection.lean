module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Order.MinimalBad

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.LongTime

theorem time_radius_slack {t u r q ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hr : ρ ≤ r) (hq : 0 ≤ q) (ht : u ≤ t) (hqr : q ≤ θ * r) :
    u + q ^ 2 ≤ t + r ^ 2 - (1 - θ ^ 2) * ρ ^ 2 := by
  have hr0 : 0 ≤ r := hρ.le.trans hr
  have hθ2 : θ ^ 2 < 1 := by nlinarith
  have hq2 := pow_le_pow_left₀ hq hqr 2
  rw [mul_pow] at hq2
  have hρ2 := pow_le_pow_left₀ hρ.le hr 2
  have hgap := mul_le_mul_of_nonneg_left hρ2 (by linarith : 0 ≤ 1 - θ ^ 2)
  nlinarith

end DifferentialGeometry.RicciFlow.LongTime
