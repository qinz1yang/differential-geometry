module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

private theorem zpow_neg_add_one_le_of_pos_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (m : ℕ) : y ^ (-((m : ℤ) + 1)) ≤ x ^ (-((m : ℤ) + 1)) := by
  rw [zpow_neg, zpow_neg]
  exact (inv_le_inv₀ (pow_pos (lt_of_lt_of_le hx hxy) (m + 1)) (pow_pos hx (m + 1))).2
    (pow_le_pow_left₀ hx.le hxy (m + 1))

theorem le_mul_zpow_of_le_on_right_half_Icc_of_mono {f : ℝ → ℝ} {tstar d A : ℝ} {m : ℕ}
    (hA : 0 ≤ A) (hd : 0 < d)
    (hwin : ∀ t ∈ Icc (tstar + d / 2) (tstar + d),
      f t ≤ A * (t - tstar) ^ (-((m : ℤ) + 1)))
    (hmono : ∀ s t, tstar < s → s ≤ t → t ≤ tstar + d → f s ≤ f t) :
    ∀ t, tstar < t → t ≤ tstar + d → f t ≤ A * (t - tstar) ^ (-((m : ℤ) + 1)) := by
  intro t ht₁ ht₂
  rcases le_or_gt (tstar + d / 2) t with hhalf | hhalf
  · exact hwin t ⟨hhalf, ht₂⟩
  · have hmid2 : tstar + d / 2 ≤ tstar + d := by linarith only [hd]
    have hlow : t - tstar ≤ d / 2 := by linarith only [hhalf]
    have hpos : 0 < t - tstar := by linarith only [ht₁]
    have hmid : f t ≤ f (tstar + d / 2) := hmono t (tstar + d / 2) ht₁ hhalf.le hmid2
    have hmid' : f (tstar + d / 2) ≤ A * (d / 2) ^ (-((m : ℤ) + 1)) := by
      simpa only [add_sub_cancel_left] using hwin (tstar + d / 2) ⟨le_rfl, hmid2⟩
    have hcmp : (d / 2) ^ (-((m : ℤ) + 1)) ≤ (t - tstar) ^ (-((m : ℤ) + 1)) :=
      zpow_neg_add_one_le_of_pos_of_le hpos hlow m
    exact hmid.trans (hmid'.trans (mul_le_mul_of_nonneg_left hcmp hA))

end DifferentialGeometry.Analysis
