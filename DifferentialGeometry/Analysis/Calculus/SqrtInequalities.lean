module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem sq_mul_le_sqrt_sub_mul_sqrt {t theta c : ℝ} (ht : 0 < t) (hθt : theta ≤ t)
    (hct : c ^ 2 * t ≤ theta / 2) :
    c ^ 2 * t ≤ (Real.sqrt t - Real.sqrt (t - theta)) * Real.sqrt t := by
  have ht0 : 0 ≤ t := ht.le
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hθ0 : 0 ≤ theta := by linarith [mul_nonneg hc0 ht0]
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  have hs' : Real.sqrt (t - theta) ^ 2 = t - theta :=
    Real.sq_sqrt (sub_nonneg.mpr hθt)
  have hamgm : Real.sqrt (t - theta) * Real.sqrt t ≤ t - theta / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (t - theta) - Real.sqrt t)]
  have hmain : theta / 2 ≤
      (Real.sqrt t - Real.sqrt (t - theta)) * Real.sqrt t := by
    nlinarith
  exact hct.trans hmain

theorem mul_sqrt_one_add_sq_sub_sqrt_one_add_sq (q : ℝ) :
    (q + Real.sqrt (1 + q ^ 2)) * (Real.sqrt (1 + q ^ 2) - q) = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + q ^ 2 by positivity)
  nlinarith [h]

theorem sqrt_one_add_sq_add_pos (q : ℝ) : 0 < q + Real.sqrt (1 + q ^ 2) := by
  have h1 : |q| < Real.sqrt (1 + q ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg q) (by linarith)
  linarith [neg_abs_le q]

theorem sqrt_le_half_div_add {Y t : Real} (hY : 0 ≤ Y) (ht : 0 < t) :
    Real.sqrt Y ≤ (Y / t + t) / 2 := by
  have hne : t ≠ 0 := ne_of_gt ht
  obtain ⟨s, hs0, rfl⟩ : ∃ s : Real, 0 ≤ s ∧ Y = s ^ 2 :=
    ⟨Real.sqrt Y, Real.sqrt_nonneg Y, (Real.sq_sqrt hY).symm⟩
  rw [Real.sqrt_sq hs0, le_div_iff₀ (by norm_num : (0 : Real) < 2), ← sub_nonneg]
  have hexp : s ^ 2 / t + t - s * 2 = (s - t) ^ 2 / t := by
    field_simp
    ring
  rw [hexp]
  positivity

end DifferentialGeometry.Analysis
