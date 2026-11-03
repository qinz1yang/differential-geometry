module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_nonneg_tendsto_atTop_of_quadratic_budget
    {R m : ℕ → ℝ} {K C : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hm : ∀ n, 0 < m n)
    (hRm : Tendsto (fun n => R n / m n) atTop atTop) :
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧ Tendsto D atTop atTop ∧
      ∀ᶠ n in atTop, 8 * K * m n * (1 + C * D n) ^ 2 < R n := by
  have hX : Tendsto (fun n => R n / m n / (8 * K)) atTop atTop :=
    hRm.atTop_div_const (by positivity)
  refine ⟨fun n => Real.sqrt (R n / m n / (8 * K)) / (4 * (C + 1)), fun n => by positivity,
    (Real.tendsto_sqrt_atTop.comp hX).atTop_div_const (by positivity), ?_⟩
  filter_upwards [hX.eventually_ge_atTop 16] with n hn
  set X := R n / m n / (8 * K) with hXdef
  have hsX : 4 ≤ Real.sqrt X := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hn
  have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt (by linarith)
  have hCD : C * (Real.sqrt X / (4 * (C + 1))) ≤ Real.sqrt X / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 : 1 + C * (Real.sqrt X / (4 * (C + 1))) ≤ Real.sqrt X / 2 := by linarith
  have h0 : 0 ≤ 1 + C * (Real.sqrt X / (4 * (C + 1))) := by positivity
  have h2 : (1 + C * (Real.sqrt X / (4 * (C + 1)))) ^ 2 ≤ X / 4 := by
    calc (1 + C * (Real.sqrt X / (4 * (C + 1)))) ^ 2 ≤ (Real.sqrt X / 2) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ = X / 4 := by rw [div_pow, hsq]; norm_num
  have hR : R n = 8 * K * m n * X := by
    rw [hXdef]
    field_simp
    exact (mul_div_cancel_right₀ (R n) (hm n).ne').symm
  have hRpos : 0 < R n := by
    rw [hR]
    have := hm n
    positivity
  have h3 : 8 * K * m n * (1 + C * (Real.sqrt X / (4 * (C + 1)))) ^ 2 ≤ 8 * K * m n * (X / 4) :=
    mul_le_mul_of_nonneg_left h2 (by have := hm n; positivity)
  nlinarith

end DifferentialGeometry.Analysis
