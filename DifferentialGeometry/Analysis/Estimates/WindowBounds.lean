module

public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem three_quarters_mul_lt_mul_of_window {c Tno Tn σ R B v : ℝ} (hc : 0 < c)
    (hTn : Tn = Tno / c) (h2 : 2 * c < Tno)
    (hwin : Tn - 1 ^ 2 / 2 ≤ σ - B / R) (hv : σ - B / R ≤ v) :
    3 * Tno / 4 < c * v := by
  have hcTn : c * (Tn - 1 ^ 2 / 2) = Tno - c / 2 := by
    rw [hTn, mul_sub, mul_div_cancel₀ Tno hc.ne']
    ring
  have h1 : c * (Tn - 1 ^ 2 / 2) ≤ c * v := mul_le_mul_of_nonneg_left (hwin.trans hv) hc.le
  linarith

theorem mul_mem_Ioc_of_window {c Tno Tn σ R B v : ℝ} (hc : 0 < c)
    (hTn : Tn = Tno / c) (h2 : 2 * c < Tno)
    (hwin : Tn - 1 ^ 2 / 2 ≤ σ - B / R) (hv : σ - B / R ≤ v) (hvT : v ≤ Tn) :
    c * v ∈ Set.Ioc (3 * Tno / 4) Tno := by
  refine ⟨three_quarters_mul_lt_mul_of_window hc hTn h2 hwin hv, ?_⟩
  have h := mul_le_mul_of_nonneg_left hvT hc.le
  rwa [hTn, mul_div_cancel₀ Tno hc.ne'] at h

end DifferentialGeometry.Analysis
