module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Group
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Field

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Analysis.Calculus

theorem eventually_two_mul_max_lt_succ_mul
    {R : ℕ → ℝ} {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hR : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) :
    ∀ᶠ n : ℕ in atTop, 2 * max A (C * R n) < ((n : ℝ) + 1) * R n := by
  have hA0 : 0 ≤ A := hA.le
  have hC0 : 0 ≤ C := hC
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * A) (2 * C))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN : max (2 * A) (2 * C) < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2A : 2 * A < (n : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) hnN
  have h2C : 2 * C < (n : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) hnN
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hRpos : 0 < R n := hn0.trans_le (hR n)
  rw [mul_max_of_nonneg A (C * R n) (by norm_num : (0 : ℝ) ≤ 2)]
  refine max_lt ?_ ?_
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hR1 : (1 : ℝ) ≤ R n := hn1.trans (hR n)
    have h1 : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * R n :=
      mul_le_mul_of_nonneg_left hR1 hn0.le
    have h2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * R n := by simpa using h1
    linarith
  · have h1 : 2 * C * R n < ((n : ℝ) + 1) * R n :=
      mul_lt_mul_of_pos_right h2C hRpos
    linarith

theorem tendsto_atTop_of_half_succ_le {x : ℕ → ℝ}
    (h : ∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ x k) :
    Tendsto x atTop atTop :=
  tendsto_atTop_mono h ((tendsto_atTop_add_const_right atTop (1 : ℝ)
    tendsto_natCast_atTop_atTop).atTop_div_const two_pos)

end DifferentialGeometry.Analysis.Calculus
