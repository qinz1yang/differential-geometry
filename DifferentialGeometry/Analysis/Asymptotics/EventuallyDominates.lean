module

public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.MinMax
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Analysis

theorem eventually_two_mul_max_lt_of_tendsto_nat_mul
    {R : ℕ → ℝ} (hR1 : ∀ᶠ n in atTop, 1 ≤ R n)
    (hR : Tendsto (fun n : ℕ => (n : ℝ) * R n) atTop atTop)
    {A C : ℝ} (_hA : 0 ≤ A) (_hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, ((n : ℝ) + 1) * R n ≤ s →
      2 * max A (C * R n) < s := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < R n := hR1.mono fun n hn => by linarith
  have hA' : ∀ᶠ n : ℕ in atTop, 2 * A < ((n : ℝ) + 1) * R n := by
    filter_upwards [hR.eventually_gt_atTop (2 * A), hpos] with n hn hnpos
    have hle : (n : ℝ) * R n ≤ ((n : ℝ) + 1) * R n :=
      mul_le_mul_of_nonneg_right (by linarith) hnpos.le
    linarith
  have hC' : ∀ᶠ n : ℕ in atTop, 2 * (C * R n) < ((n : ℝ) + 1) * R n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * C), hpos]
      with n hn hnpos
    have hn' : 2 * C < (n : ℝ) + 1 := by linarith
    have hstep : 2 * C * R n < ((n : ℝ) + 1) * R n := mul_lt_mul_of_pos_right hn' hnpos
    linarith
  filter_upwards [hA', hC'] with n hAn hCn
  intro s hs
  have heq : 2 * max A (C * R n) = max (2 * A) (2 * (C * R n)) := by
    rw [mul_max_of_nonneg]
    linarith
  have hmax : 2 * max A (C * R n) < ((n : ℝ) + 1) * R n := by
    rw [heq]
    exact max_lt_iff.2 ⟨hAn, hCn⟩
  exact lt_of_lt_of_le hmax hs

end DifferentialGeometry.Analysis
