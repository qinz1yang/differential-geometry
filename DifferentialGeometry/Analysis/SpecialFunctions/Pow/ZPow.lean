module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem zpow_neg_succ_bound_of_coefficient_le {f : ℝ → ℝ} {A A' : ℕ → ℝ} {m : ℕ}
    {tstar : ℝ} (hA : A m ≤ A' m)
    (h : ∀ t, tstar < t → f t ≤ A m * (t - tstar) ^ (-((m : ℤ) + 1))) :
    ∀ t, tstar < t → f t ≤ A' m * (t - tstar) ^ (-((m : ℤ) + 1)) := by
  intro t ht
  exact (h t ht).trans (mul_le_mul_of_nonneg_right hA
    (zpow_nonneg (by linarith only [ht] : (0 : ℝ) ≤ t - tstar) _))

theorem zpow_neg_succ_pos {t tstar : ℝ}
    {coefficient : ℕ → ℝ} {m : ℕ} (hcoef : 0 < coefficient m) (h : tstar < t) :
    0 < coefficient m * (t - tstar) ^ (-((m : ℤ) + 1)) := by
  refine mul_pos hcoef ?_
  rw [zpow_neg]
  exact inv_pos.mpr (zpow_pos (sub_pos.mpr h) _)

theorem one_lt_zpow_neg_succ {t tstar : ℝ}
    (h0 : 0 < t - tstar) (h1 : t - tstar < 1) :
    1 < (t - tstar) ^ (-(1 : ℤ)) := by
  rw [zpow_neg_one]
  have hpos : 0 < (t - tstar)⁻¹ := inv_pos.mpr h0
  have hmul : (t - tstar) * (t - tstar)⁻¹ < 1 * (t - tstar)⁻¹ :=
    mul_lt_mul_of_pos_right h1 hpos
  rwa [mul_inv_cancel₀ (ne_of_gt h0), one_mul] at hmul

theorem zpow_neg_succ_nonneg {t tstar : ℝ} (h : tstar ≤ t) (m : ℕ) :
    0 ≤ (t - tstar) ^ (-((m : ℤ) + 1)) :=
  zpow_nonneg (sub_nonneg.mpr h) _

end DifferentialGeometry.Analysis
