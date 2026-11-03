module

public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Analysis

theorem eventually_mul_lt_of_le_of_superlinear
    {S R Q : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hRQ : ∀ᶠ n in atTop, R n ≤ Q n)
    (hS : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤ S n) :
    ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M * R n < S n := by
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt M
  filter_upwards [hRQ, hS, eventually_ge_atTop N] with n hRQn hSn hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hMn : M < (n : ℝ) + 1 := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm0 : 0 < max ((n : ℝ) + 1) (Q n) := lt_of_lt_of_le hn0 (le_max_left _ _)
  rcases le_or_gt M 0 with hM | hM
  · have hMR : M * R n ≤ 0 := by nlinarith [hR n]
    have hpos : 0 < ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) := mul_pos hn0 hm0
    linarith
  · have hRQmax : R n ≤ max ((n : ℝ) + 1) (Q n) := hRQn.trans (le_max_right _ _)
    calc M * R n ≤ M * max ((n : ℝ) + 1) (Q n) :=
          mul_le_mul_of_nonneg_left hRQmax hM.le
      _ < ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) :=
          mul_lt_mul_of_pos_right hMn hm0
      _ ≤ S n := hSn

end DifferentialGeometry.Analysis
