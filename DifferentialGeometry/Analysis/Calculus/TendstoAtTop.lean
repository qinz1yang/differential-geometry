module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Analysis

theorem tendsto_mul_margin_atTop_iff_forall_window
    {α : Type*} {l : Filter α} {t s r Q : α → ℝ}
    (hQ : ∀ᶠ x in l, 0 < Q x) :
    Tendsto (fun x => Q x * (s x - (t x - r x ^ 2 / 2))) l atTop ↔
      ∀ T : ℝ, 0 < T → ∀ᶠ x in l, t x - r x ^ 2 / 2 ≤ s x - T / Q x := by
  constructor
  · intro h T _
    filter_upwards [hQ, h.eventually_ge_atTop T] with x hq hm
    have h' : T / Q x ≤ s x - (t x - r x ^ 2 / 2) := by
      rw [div_le_iff₀ hq]
      linarith
    linarith
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hQ, h (max b 1) (lt_max_of_lt_right one_pos)] with x hq hw
    have h' : max b 1 / Q x ≤ s x - (t x - r x ^ 2 / 2) := by linarith
    rw [div_le_iff₀ hq] at h'
    linarith [le_max_left b 1]

end DifferentialGeometry.Analysis
