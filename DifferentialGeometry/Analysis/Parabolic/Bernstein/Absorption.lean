module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

theorem bernstein_absorption {a b C F Y t T L : Real}
    (ha : 0 < a) (hab : a ≤ b) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (ht : 0 < t) (htT : t ≤ T)
    (hlow : a * Y ≤ F) (hhigh : F ≤ b * Y)
    (hL : L ≤ -(2 / 5) * Y ^ 2 / t + C * (Y / t) + C * t) :
    L ≤ -(1 / (5 * b ^ 2) / t) * F ^ 2 +
      (5 * b ^ 2 / 4 * (C / a) ^ 2 + C * T ^ 2) / t := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hane : a ≠ 0 := ne_of_gt ha
  have hbne : b ≠ 0 := ne_of_gt hb
  have htne : t ≠ 0 := ne_of_gt ht
  have hbsq : (0 : Real) < b ^ 2 := by positivity
  have hF0 : 0 ≤ F := le_trans (mul_nonneg ha.le hY) hlow
  have hFsq : F ^ 2 ≤ b ^ 2 * Y ^ 2 := by
    nlinarith [mul_self_le_mul_self hF0 hhigh]
  have hmono : ∀ p q : Real, p ≤ q → p / t ≤ q / t := by
    intro p q hpq
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hpq (by positivity)
  have hnum : -(2 / 5) * Y ^ 2 + C * Y + C * t ^ 2 ≤
      -(1 / (5 * b ^ 2)) * F ^ 2 + (5 * b ^ 2 / 4 * (C / a) ^ 2 + C * T ^ 2) := by
    rw [← sub_nonneg]
    have hid : -(1 / (5 * b ^ 2)) * F ^ 2 + (5 * b ^ 2 / 4 * (C / a) ^ 2 + C * T ^ 2) -
        (-(2 / 5) * Y ^ 2 + C * Y + C * t ^ 2) =
        2 * (b ^ 2 * Y ^ 2 - F ^ 2) / (5 * b ^ 2) +
          (2 * F - 5 * b ^ 2 * (C / a)) ^ 2 / (20 * b ^ 2) +
          C / a * (F - a * Y) + C * (T ^ 2 - t ^ 2) := by
      field_simp
      ring
    rw [hid]
    have h1 : (0 : Real) ≤ 2 * (b ^ 2 * Y ^ 2 - F ^ 2) / (5 * b ^ 2) := by
      have hd : (0 : Real) ≤ b ^ 2 * Y ^ 2 - F ^ 2 := by linarith [hFsq]
      positivity
    have h2 : (0 : Real) ≤ (2 * F - 5 * b ^ 2 * (C / a)) ^ 2 / (20 * b ^ 2) := by positivity
    have h3 : (0 : Real) ≤ C / a * (F - a * Y) :=
      mul_nonneg (by positivity) (by linarith [hlow])
    have h4 : (0 : Real) ≤ C * (T ^ 2 - t ^ 2) :=
      mul_nonneg hC (by nlinarith [mul_self_le_mul_self ht.le htT])
    linarith
  have hsrc : -(2 / 5) * Y ^ 2 / t + C * (Y / t) + C * t =
      (-(2 / 5) * Y ^ 2 + C * Y + C * t ^ 2) / t := by
    field_simp
  have hgoal : -(1 / (5 * b ^ 2) / t) * F ^ 2 +
      (5 * b ^ 2 / 4 * (C / a) ^ 2 + C * T ^ 2) / t =
      (-(1 / (5 * b ^ 2)) * F ^ 2 + (5 * b ^ 2 / 4 * (C / a) ^ 2 + C * T ^ 2)) / t := by
    field_simp
  rw [hsrc] at hL
  rw [hgoal]
  exact hL.trans (hmono _ _ hnum)

end DifferentialGeometry.Analysis.Parabolic
