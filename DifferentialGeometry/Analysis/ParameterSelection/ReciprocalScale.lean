module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.ParameterSelection

theorem exists_pos_le_of_lt_mul_inv_sq {d r C : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hC : 0 < C) (q : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ q < C * ((d * ρ) ^ 2)⁻¹ ∧
      ((d * ρ)^2)⁻¹ ≤ max ((d * r)^2)⁻¹ (4 * (max q 0 + 1) / C) := by
  let b := max q 0 + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hqb : q < b := by dsimp [b]; linarith [le_max_left q 0]
  let z := Real.sqrt (C / b) / (2 * d)
  have hz : 0 < z := div_pos (Real.sqrt_pos.2 (div_pos hC hb)) (by positivity)
  have hzsquare : (d * z)^2 = C / (4 * b) := by
    have hsqrt := Real.sq_sqrt (div_pos hC hb).le
    have hdz : d * z = Real.sqrt (C / b) / 2 := by
      dsimp [z]
      field_simp
    rw [hdz, div_pow, hsqrt]
    field_simp
    norm_num
  have hzscale : ((d * z)^2)⁻¹ = 4 * b / C := by
    rw [hzsquare, inv_div]
  let ρ := min r z
  have hρ : 0 < ρ := lt_min hr hz
  have hscale : 4 * b / C ≤ ((d * ρ)^2)⁻¹ := by
    rw [← hzscale]
    apply inv_anti₀ (sq_pos_of_pos (mul_pos hd hρ))
    have hp := mul_le_mul_of_nonneg_left (min_le_right r z) hd.le
    dsimp [ρ]
    nlinarith [mul_pos hd hz, mul_pos hd hρ]
  refine ⟨ρ, hρ, min_le_left _ _, ?_, ?_⟩
  · have hc := mul_le_mul_of_nonneg_left hscale hC.le
    have hc' : C * (4 * b / C) = 4 * b := by field_simp
    rw [hc'] at hc
    exact hqb.trans_le (by linarith)
  · dsimp [ρ]
    rcases le_total r z with h | h
    · rw [min_eq_left h]
      exact le_max_left _ _
    · rw [min_eq_right h, hzscale]
      exact le_max_right _ _

end DifferentialGeometry.Analysis.ParameterSelection
