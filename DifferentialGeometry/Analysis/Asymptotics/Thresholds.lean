module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Analysis

theorem eventually_one_le_of_tendsto {R S : ℕ → ℝ} (hRlim : Tendsto R atTop atTop)
    (hRn : ∀ n, R n = S n) : ∀ᶠ n in atTop, 1 ≤ S n := by
  filter_upwards [hRlim.eventually_ge_atTop 1] with n hn
  rw [← hRn n]
  exact hn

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

theorem eventually_threshold_le {T₁ B : ℝ} (hT₁ : T₁ < 1)
    {σ R T₀ : ℕ → ℝ} (hσ : ∀ k, 1 ≤ σ k) (hR : ∀ k : ℕ, (k : ℝ) + 1 ≤ R k)
    (hT₀ : ∀ k, T₀ k ≤ σ k - B / R k) :
    ∀ᶠ k in atTop, max (T₀ k) T₁ ≤ σ k - B / R k := by
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_mono hR (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact eventually_max_le_sub_div_of_tendsto_atTop
    (a := 1) hT₁ (Filter.Eventually.of_forall hσ) hRtop (Filter.Eventually.of_forall hT₀)

end DifferentialGeometry.Analysis
