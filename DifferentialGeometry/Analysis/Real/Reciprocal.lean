module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Star
public import Mathlib.Data.Rat.Star
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

set_option autoImplicit false

private theorem le_six_of_pairwise_sum_eq_mul {a b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (e : b * c + a * c + a * b = a * b * c) : a ≤ 6 := by
  by_contra h
  have h7 : 7 ≤ a := by omega
  rcases Nat.lt_or_ge b 3 with hb3 | hb3
  · have hb2 : b = 2 := by omega
    subst hb2
    rcases Nat.lt_or_ge c 3 with hc3 | hc3
    · have hc2 : c = 2 := by omega
      subst hc2
      omega
    · nlinarith
  · rcases Nat.lt_or_ge c 3 with hc3 | hc3
    · have hc2 : c = 2 := by omega
      subst hc2
      nlinarith
    · nlinarith [Nat.mul_le_mul_right (a * c) hb3, Nat.mul_le_mul_right (a * b) hc3,
        Nat.mul_le_mul_right (b * c) h7, Nat.mul_le_mul hb3 hc3]

theorem three_reciprocals_eq_one {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : (1 : ℚ) / a + 1 / b + 1 / c = 1) :
    (a, b, c) ∈ ({(2, 3, 6), (2, 6, 3), (3, 2, 6), (3, 6, 2), (6, 2, 3), (6, 3, 2),
      (2, 4, 4), (4, 2, 4), (4, 4, 2), (3, 3, 3)} : Finset (ℕ × ℕ × ℕ)) := by
  have ha0 : (a : ℚ) ≠ 0 := by positivity
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hc0 : (c : ℚ) ≠ 0 := by positivity
  have hQ : ((b * c + a * c + a * b : ℕ) : ℚ) = (a * b * c : ℕ) := by
    field_simp [ha0, hb0, hc0] at h
    push_cast
    nlinarith [h]
  have he : b * c + a * c + a * b = a * b * c := by
    exact_mod_cast hQ
  have ha6 : a ≤ 6 := le_six_of_pairwise_sum_eq_mul hb hc he
  have hb6 : b ≤ 6 := le_six_of_pairwise_sum_eq_mul ha hc (by nlinarith [he])
  have hc6 : c ≤ 6 := le_six_of_pairwise_sum_eq_mul ha hb (by nlinarith [he])
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals
    first
      | norm_num at h; done
      | decide

namespace Real

theorem pos_of_mul_eq_pos {D S S' A b n : ℝ} (hn : 0 < n)
    (h : D * n = S * S' * A * b) (hpos : 0 < S * S' * A * b) : 0 < D :=
  (mul_pos_iff_of_pos_right hn).1 (h ▸ hpos)

theorem eq_pi_div_of_mul_eq_pi {p : ℕ} (hp : 0 < p) {θ : ℝ} (hθ : θ * p = Real.pi) :
    θ = Real.pi / p := by
  rw [← hθ, mul_div_cancel_right₀ _ (by exact_mod_cast hp.ne')]

end Real

namespace DifferentialGeometry.Analysis.Real

theorem mul_inv_sq_le_inv {N a ρT : ℝ} (ha : 0 < a) (hρT : 0 < ρT)
    (h : N * a ≤ ρT ^ 2) : N * (ρT ^ 2)⁻¹ ≤ a⁻¹ := by
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hρT 2), inv_mul_eq_div, le_div_iff₀ ha]
  exact h

end DifferentialGeometry.Analysis.Real
