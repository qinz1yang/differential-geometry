module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Analysis

theorem eventually_max_le_sub_div_of_tendsto_atTop
    {σ R T₀ : ℕ → ℝ} {T₁ B a : ℝ} (hT₁ : T₁ < a)
    (hσ : ∀ᶠ k in atTop, a ≤ σ k)
    (hR : Tendsto R atTop atTop)
    (hT₀ : ∀ᶠ k in atTop, T₀ k ≤ σ k - B / R k) :
    ∀ᶠ k in atTop, max (T₀ k) T₁ ≤ σ k - B / R k := by
  have ha : 0 < a - T₁ := sub_pos.mpr hT₁
  have hRpos : ∀ᶠ k in atTop, 0 < R k :=
    hR.eventually (eventually_gt_atTop 0)
  have hbound : ∀ᶠ k in atTop, B / R k ≤ a - T₁ := by
    filter_upwards [hR.eventually (eventually_gt_atTop (B / (a - T₁))), hRpos] with k hk hkpos
    rw [div_lt_iff₀ ha] at hk
    rw [div_le_iff₀ hkpos]
    linarith
  filter_upwards [hσ, hT₀, hbound] with k hσk hT₀k hbk
  exact max_le hT₀k (by linarith)

end DifferentialGeometry.Analysis
