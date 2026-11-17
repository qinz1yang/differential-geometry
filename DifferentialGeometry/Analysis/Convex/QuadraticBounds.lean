module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem quadratic_lt_of_endpoints {α β γ a b x M : ℝ} (hα : 0 ≤ α) (hax : a ≤ x) (hxb : x ≤ b)
    (ha : α * a ^ 2 + β * a + γ < M) (hb : α * b ^ 2 + β * b + γ < M) :
    α * x ^ 2 + β * x + γ < M := by
  rcases eq_or_lt_of_le (hax.trans hxb) with h | h
  · have : x = a := le_antisymm (h ▸ hxb) hax
    rw [this]
    exact ha
  · have h1 : 0 ≤ x - a := sub_nonneg.2 hax
    have h2 : 0 ≤ b - x := sub_nonneg.2 hxb
    have key : (b - a) * (α * x ^ 2 + β * x + γ - M) =
        (b - x) * (α * a ^ 2 + β * a + γ - M) + (x - a) * (α * b ^ 2 + β * b + γ - M) -
          α * (b - a) * ((x - a) * (b - x)) := by ring
    have h3 : (b - x) * (α * a ^ 2 + β * a + γ - M) +
        (x - a) * (α * b ^ 2 + β * b + γ - M) < 0 := by
      rcases eq_or_lt_of_le h1 with h4 | h4
      · have : b - x > 0 := by linarith
        nlinarith
      · nlinarith
    have h5 : 0 ≤ α * (b - a) * ((x - a) * (b - x)) := by
      apply mul_nonneg (mul_nonneg hα (by linarith)) (mul_nonneg h1 h2)
    have h6 : (b - a) * (α * x ^ 2 + β * x + γ - M) < 0 := by linarith
    have h7 : α * x ^ 2 + β * x + γ - M < 0 := by
      by_contra hc
      have : 0 ≤ (b - a) * (α * x ^ 2 + β * x + γ - M) :=
        mul_nonneg (by linarith) (not_lt.1 hc)
      linarith
    linarith

theorem radial_quadratic_lt_of_endpoints {m ξ₀ y₀ M a b Y : ℝ} (hab : a ≤ Y) (hb : Y ≤ b)
    (ha : (m * a - ξ₀) ^ 2 + (a - y₀) ^ 2 < M) (hb' : (m * b - ξ₀) ^ 2 + (b - y₀) ^ 2 < M) :
    (m * Y - ξ₀) ^ 2 + (Y - y₀) ^ 2 < M := by
  have e : ∀ u : ℝ, (m * u - ξ₀) ^ 2 + (u - y₀) ^ 2 =
      (1 + m ^ 2) * u ^ 2 + (-2 * (m * ξ₀ + y₀)) * u + (ξ₀ ^ 2 + y₀ ^ 2) := fun u => by ring
  rw [e] at ha hb' ⊢
  exact quadratic_lt_of_endpoints (by positivity) hab hb ha hb'

theorem bilinear_quadratic_lt_of_rectangle {m₀ m₁ Y₀ Y₁ ξ₀ y₀ M : ℝ}
    (h00 : (m₀ * Y₀ - ξ₀) ^ 2 + (Y₀ - y₀) ^ 2 < M) (h01 : (m₀ * Y₁ - ξ₀) ^ 2 + (Y₁ - y₀) ^ 2 < M)
    (h10 : (m₁ * Y₀ - ξ₀) ^ 2 + (Y₀ - y₀) ^ 2 < M) (h11 : (m₁ * Y₁ - ξ₀) ^ 2 + (Y₁ - y₀) ^ 2 < M)
    {m Y : ℝ} (hm0 : m₀ ≤ m) (hm1 : m ≤ m₁) (hY0 : Y₀ ≤ Y) (hY1 : Y ≤ Y₁) :
    (m * Y - ξ₀) ^ 2 + (Y - y₀) ^ 2 < M := by
  have hA := radial_quadratic_lt_of_endpoints hY0 hY1 h00 h01
  have hB := radial_quadratic_lt_of_endpoints hY0 hY1 h10 h11
  have e : ∀ u : ℝ, (u * Y - ξ₀) ^ 2 + (Y - y₀) ^ 2 =
      Y ^ 2 * u ^ 2 + (-2 * ξ₀ * Y) * u + (ξ₀ ^ 2 + (Y - y₀) ^ 2) := fun u => by ring
  rw [e] at hA hB ⊢
  exact quadratic_lt_of_endpoints (sq_nonneg Y) hm0 hm1 hA hB

end DifferentialGeometry.Analysis
