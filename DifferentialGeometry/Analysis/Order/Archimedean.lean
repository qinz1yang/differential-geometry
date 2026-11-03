module

public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.MinMax
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Analysis.Order

theorem eventually_mul_lt_of_le_mul_max {s q R : ℕ → ℝ} (hRpos : ∀ n, 0 < R n)
    (hRQ : ∀ᶠ n in atTop, R n ≤ q n)
    (hscale : ∀ n : ℕ, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (q n) ≤ s n) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * R n < s n := by
  rcases le_or_gt M 0 with hM | hM
  · filter_upwards with n
    have hshift : (0 : ℝ) < (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hmaxpos : (0 : ℝ) < max ((n : ℝ) + 1) (q n) :=
      lt_of_lt_of_le hshift (le_max_left _ _)
    have hspos : 0 < s n := lt_of_lt_of_le (mul_pos hshift hmaxpos) (hscale n)
    have hMR : M * R n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM (hRpos n).le
    linarith
  · have hshift : ∀ᶠ n : ℕ in atTop, M < (n : ℝ) + 1 := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop M] with n hn
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    filter_upwards [hRQ, hshift] with n hRQn hnM
    have hmaxpos : (0 : ℝ) < max ((n : ℝ) + 1) (q n) := by
      have hshift0 : (0 : ℝ) < (n : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact lt_of_lt_of_le hshift0 (le_max_left _ _)
    have h1 : M * R n ≤ M * max ((n : ℝ) + 1) (q n) :=
      mul_le_mul_of_nonneg_left (hRQn.trans (le_max_right _ _)) hM.le
    have h2 : M * max ((n : ℝ) + 1) (q n) < ((n : ℝ) + 1) * max ((n : ℝ) + 1) (q n) :=
      mul_lt_mul_of_pos_right hnM hmaxpos
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (hscale n))

end DifferentialGeometry.Analysis.Order
