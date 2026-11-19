module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Real

theorem one_le_sin_add_cos {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) :
    1 ≤ Real.sin θ + Real.cos θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  have hsq : 1 ≤ (Real.sin θ + Real.cos θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg hs.le hc]
  have hnonneg : 0 ≤ Real.sin θ + Real.cos θ := by linarith [hs.le, hc]
  exact (sq_le_sq₀ zero_le_one hnonneg).mp (by simpa using hsq)

theorem angle_open_combo_swap {τ x y : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hx : 0 < x ∧ x < Real.pi) (hy : 0 < y ∧ y < Real.pi) :
    0 < τ * x + (1 - τ) * y ∧ τ * x + (1 - τ) * y < Real.pi := by
  constructor
  · rcases eq_or_lt_of_le h0 with rfl | hτ
    · simpa using hy.1
    · have hx0 : 0 < τ * x := mul_pos hτ hx.1
      have hy0 : 0 ≤ (1 - τ) * y := mul_nonneg (sub_nonneg.2 h1) hy.1.le
      linarith
  · rcases eq_or_lt_of_le h0 with rfl | hτ
    · simpa using hy.2
    · rcases lt_or_eq_of_le h1 with hτ1 | rfl
      · have hx' : τ * x < τ * Real.pi := mul_lt_mul_of_pos_left hx.2 hτ
        have hy' : (1 - τ) * y < (1 - τ) * Real.pi :=
          mul_lt_mul_of_pos_left hy.2 (sub_pos.2 hτ1)
        nlinarith
      · simpa using hx.2

theorem div_two_le_pi_of_le_pi_div_two (θ : ℝ) (h0 : 0 < θ) (h : θ ≤ Real.pi / 2) :
    θ / 2 ≤ Real.pi := by
  linarith [Real.pi_pos]

theorem convex_mem_angle {τ x y : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hx : 0 ≤ x ∧ x ≤ Real.pi)
    (hy : 0 ≤ y ∧ y ≤ Real.pi) : 0 ≤ (1 - τ) * x + τ * y ∧ (1 - τ) * x + τ * y ≤ Real.pi := by
  constructor <;> nlinarith only [h0, h1, hx, hy]

theorem convex_angle {s x y : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : 0 ≤ x ∧ x ≤ Real.pi)
    (hy : 0 ≤ y ∧ y ≤ Real.pi) : 0 ≤ s * x + (1 - s) * y ∧ s * x + (1 - s) * y ≤ Real.pi := by
  have h := convex_mem_angle (τ := s) (x := y) (y := x) h0 h1 hy hx
  simpa [add_comm] using h

theorem angle_open_combo {τ x y : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hx : 0 < x ∧ x < Real.pi)
    (hy : 0 < y ∧ y < Real.pi) :
    0 < (1 - τ) * x + τ * y ∧ (1 - τ) * x + τ * y < Real.pi := by
  have a := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (min_le_left x y))
  have b := mul_nonneg h0 (sub_nonneg.2 (min_le_right x y))
  have c := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (le_max_left x y))
  have d := mul_nonneg h0 (sub_nonneg.2 (le_max_right x y))
  have hm := lt_min hx.1 hy.1
  have hM := max_lt hx.2 hy.2
  constructor <;> nlinarith

theorem half_le_sin_pi_div {p : ℕ} (h2 : 2 ≤ p) (h6 : p ≤ 6) :
    1 / 2 ≤ Real.sin (Real.pi / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) h2)
  have h1 : Real.pi / 6 ≤ Real.pi / p :=
    div_le_div_of_nonneg_left Real.pi_pos.le hp (by exact_mod_cast h6)
  have hp2 : Real.pi / p ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast h2)
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hp2 h1

end DifferentialGeometry.Analysis.Real
