module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eventually_two_mul_max_lt_mul_of_scale_separation
    {c Q R s : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (hR : ∀ n, 0 < R n)
    (hRQ : ∀ n, R n ≤ c n * Q n)
    (hscale : ∀ n : ℕ, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤ s n)
    {A C : ℝ} (_hA : 0 ≤ A) (_hC : 0 ≤ C) :
    ∀ᶠ n in atTop, 2 * max A (C * R n) < c n * s n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * A) (2 * C) + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbig : max (2 * A) (2 * C) < (n : ℝ) + 1 := by
    linarith
  have hA' : 2 * A < (n : ℝ) + 1 := (le_max_left _ _).trans_lt hbig
  have hC' : 2 * C < (n : ℝ) + 1 := (le_max_right _ _).trans_lt hbig
  have hmul : c n * (((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n)) =
      ((n : ℝ) + 1) * max ((n : ℝ) + 1) (c n * Q n) := by
    calc
      c n * (((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n))
          = ((n : ℝ) + 1) * (c n * max (((n : ℝ) + 1) / c n) (Q n)) := by ring
      _ = ((n : ℝ) + 1) * max ((n : ℝ) + 1) (c n * Q n) := by
            rw [mul_max_of_nonneg _ _ (hc n).le, mul_div_cancel₀ _ (hc n).ne']
  have hcs : ((n : ℝ) + 1) * max ((n : ℝ) + 1) (c n * Q n) ≤ c n * s n := by
    calc
      ((n : ℝ) + 1) * max ((n : ℝ) + 1) (c n * Q n)
          = c n * (((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n)) := hmul.symm
      _ ≤ c n * s n := mul_le_mul_of_nonneg_left (hscale n) (hc n).le
  have hsquare : ((n : ℝ) + 1) ^ 2 ≤ c n * s n := by
    calc
      ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 1) := by ring
      _ ≤ ((n : ℝ) + 1) * max ((n : ℝ) + 1) (c n * Q n) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ c n * s n := hcs
  have hlinear : ((n : ℝ) + 1) * R n ≤ c n * s n := by
    calc
      ((n : ℝ) + 1) * R n
          ≤ ((n : ℝ) + 1) * max ((n : ℝ) + 1) (c n * Q n) :=
            mul_le_mul_of_nonneg_left ((hRQ n).trans (le_max_right _ _)) (by positivity)
      _ ≤ c n * s n := hcs
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
  constructor
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsq : 2 * A < ((n : ℝ) + 1) ^ 2 := by nlinarith
    exact hsq.trans_le hsquare
  · have hprod : 2 * C * R n < ((n : ℝ) + 1) * R n := by
      exact mul_lt_mul_of_pos_right hC' (hR n)
    exact (show 2 * (C * R n) < ((n : ℝ) + 1) * R n by nlinarith).trans_le hlinear

end DifferentialGeometry.Analysis
