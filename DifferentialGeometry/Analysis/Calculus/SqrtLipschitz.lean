module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
namespace Real

private theorem abs_sqrt_sq_add_sq_sub_le_of_nonneg (A b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |sqrt (A ^ 2 + b ^ 2) - sqrt (A ^ 2 + c ^ 2)| ≤ |b - c| := by
  have step (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      sqrt (A ^ 2 + b ^ 2) ≤ sqrt (A ^ 2 + c ^ 2) + |b - c| := by
    have hs := sq_sqrt (show 0 ≤ A ^ 2 + b ^ 2 by positivity)
    have ht := sq_sqrt (show 0 ≤ A ^ 2 + c ^ 2 by positivity)
    have hn := sqrt_nonneg (A ^ 2 + b ^ 2)
    have hm := sqrt_nonneg (A ^ 2 + c ^ 2)
    have hd := abs_nonneg (b - c)
    have hbc : b ≤ c + |b - c| := by linarith [le_abs_self (b - c)]
    have hcs : c ≤ sqrt (A ^ 2 + c ^ 2) := by nlinarith [sq_nonneg A]
    have hbcs : b ^ 2 ≤ (c + |b - c|) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hcs) hd]
  exact abs_le.mpr ⟨by linarith [step c b hc hb, abs_sub_comm b c],
    by linarith [step b c hb hc]⟩

theorem abs_sqrt_sq_add_sq_sub_le_of_abs (A d e : ℝ) :
    |sqrt (A ^ 2 + d ^ 2) - sqrt (A ^ 2 + e ^ 2)| ≤ |d - e| := by
  have h := abs_sqrt_sq_add_sq_sub_le_of_nonneg A |d| |e| (abs_nonneg d) (abs_nonneg e)
  have h' : |sqrt (A ^ 2 + d ^ 2) - sqrt (A ^ 2 + e ^ 2)| ≤ abs (|d| - |e|) := by
    simpa [sq_abs] using h
  exact h'.trans (abs_abs_sub_abs_le_abs_sub d e)

end Real

namespace DifferentialGeometry.MetricGeometry

theorem sqrt_sq_add_sq_le (A B A' B' : ℝ) :
    √(A ^ 2 + B ^ 2) ≤ √(A' ^ 2 + B' ^ 2) + (|A - A'| + |B - B'|) := by
  have hQ0 : 0 ≤ √(A' ^ 2 + B' ^ 2) := Real.sqrt_nonneg _
  have hQ2 : √(A' ^ 2 + B' ^ 2) ^ 2 = A' ^ 2 + B' ^ 2 := Real.sq_sqrt (by positivity)
  set Q := √(A' ^ 2 + B' ^ 2) with hQ
  have hA' : |A'| ≤ Q := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg B']) hQ0 |> fun h =>
    abs_le.mpr h
  have hB' : |B'| ≤ Q := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg A']) hQ0 |> fun h =>
    abs_le.mpr h
  have h1 : A' * (A - A') ≤ Q * |A - A'| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hA' (abs_nonneg _)))
  have h2 : B' * (B - B') ≤ Q * |B - B'| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hB' (abs_nonneg _)))
  have h3 : (A - A') ^ 2 = |A - A'| ^ 2 := (sq_abs _).symm
  have h4 : (B - B') ^ 2 = |B - B'| ^ 2 := (sq_abs _).symm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (A - A')) (abs_nonneg (B - B'))]

end DifferentialGeometry.MetricGeometry

namespace Real

theorem abs_sqrt_sq_add_sq_sub_le_l1 (A B A' B' : ℝ) :
    |√(A ^ 2 + B ^ 2) - √(A' ^ 2 + B' ^ 2)| ≤ |A - A'| + |B - B'| := by
  rw [abs_le]
  have h1 := DifferentialGeometry.MetricGeometry.sqrt_sq_add_sq_le A B A' B'
  have h2 := DifferentialGeometry.MetricGeometry.sqrt_sq_add_sq_le A' B' A B
  rw [abs_sub_comm A' A, abs_sub_comm B' B] at h2
  constructor <;> linarith

end Real
