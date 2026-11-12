module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Analysis

theorem tendsto_age_mul_of_selection {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {t s r Q : ℕ → ℝ}
    (hQ : ∀ n, 0 < Q n) (hs : ∀ n, t n - r n ^ 2 / 2 ≤ s n) (hr : ∀ n, r n ^ 2 ≤ t n)
    (h : Tendsto (fun n => t n * Q n) atTop atTop) :
    Tendsto (fun n => (a₀ + s n) * Q n) atTop atTop := by
  have h2 : Tendsto (fun n => (1 / 2 : ℝ) * (t n * Q n)) atTop atTop :=
    h.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono (fun n => ?_) h2
  have h1 : 0 ≤ a₀ + s n - t n / 2 := by linarith [hs n, hr n]
  nlinarith [mul_nonneg h1 (hQ n).le]

end DifferentialGeometry.Analysis
