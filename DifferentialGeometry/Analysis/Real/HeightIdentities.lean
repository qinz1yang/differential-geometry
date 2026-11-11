module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem le_mul_of_height_identities {s K e₁ e₂ Y N t₁ t₂ : ℝ} (hs : 0 < s) (hsK : s ^ 2 = K)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hY : 0 < Y) (hN : Y ^ 2 ≤ N) (ht₁ : 0 ≤ t₁)
    (htt : t₁ * t₂ < 1) (hg₁ : t₁ * K ≤ e₁ ^ 2) (hg₂ : t₂ * K ≤ e₂ ^ 2)
    (I1 : s * e₁ * (1 + t₁ * N) = Y * (e₁ ^ 2 + t₁ * K))
    (I2 : s * e₂ * (N + t₂) = Y * (e₂ ^ 2 + t₂ * K)) : K ≤ e₁ * e₂ := by
  subst hsK
  have step1 : s * Y ≤ e₂ := by
    by_contra hc
    have hlt : e₂ < s * Y := not_le.1 hc
    have key : e₂ * (s ^ 2 * Y * (Y ^ 2 - N)) =
        Y * (s * Y - e₂) * (e₂ * s * Y - t₂ * s ^ 2) := by
      linear_combination (-(s * Y)) * I2
    have h1 : e₂ * (s ^ 2 * Y * (Y ^ 2 - N)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos he₂.le
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg s) hY.le)
          (sub_nonpos.mpr hN))
    have h2 : 0 < e₂ * s * Y - t₂ * s ^ 2 := by
      have hsq : t₂ * s ^ 2 < e₂ * (s * Y) :=
        lt_of_le_of_lt (by simpa only [pow_two] using hg₂)
          (mul_lt_mul_of_pos_left hlt he₂)
      exact sub_pos.mpr (by simpa only [mul_assoc] using hsq)
    have h3 : 0 < Y * (s * Y - e₂) * (e₂ * s * Y - t₂ * s ^ 2) :=
      mul_pos (mul_pos hY (sub_pos.mpr hlt)) h2
    exact (not_lt_of_ge (key ▸ h1)) h3
  have hG : Y * s ^ 4 - s ^ 3 * (1 + t₁ * N) * e₂ + t₁ * s ^ 2 * Y * e₂ ^ 2 =
      s ^ 3 * (1 - t₁ * t₂) * (Y * s - e₂) := by
    linear_combination (-(s ^ 2 * t₁)) * I2
  have hGle : Y * s ^ 4 - s ^ 3 * (1 + t₁ * N) * e₂ + t₁ * s ^ 2 * Y * e₂ ^ 2 ≤ 0 := by
    rw [hG]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (pow_nonneg hs.le 3) (sub_pos.mpr htt).le)
      (sub_nonpos.mpr (by simpa only [mul_comm] using step1))
  by_contra hc
  have hlt : e₁ * e₂ < s ^ 2 := not_le.1 hc
  have key2 : e₁ * (Y * s ^ 4 - s ^ 3 * (1 + t₁ * N) * e₂ + t₁ * s ^ 2 * Y * e₂ ^ 2) =
      Y * (s ^ 2 - e₁ * e₂) * (e₁ * s ^ 2 - t₁ * s ^ 2 * e₂) := by
    linear_combination (-(e₂ * s ^ 2)) * I1
  have h4 : 0 < e₁ * s ^ 2 - t₁ * s ^ 2 * e₂ := by
    have hs2 : 0 < s ^ 2 := pow_pos hs 2
    rcases ht₁.lt_or_eq with ht | ht
    · have h5 : t₁ * (e₁ * e₂) < t₁ * s ^ 2 := mul_lt_mul_of_pos_left hlt ht
      have hprod : e₁ * (t₁ * e₂) < e₁ * e₁ := by
        calc
          e₁ * (t₁ * e₂) = t₁ * (e₁ * e₂) := by ring
          _ < t₁ * s ^ 2 := h5
          _ ≤ e₁ * e₁ := by simpa only [pow_two] using hg₁
      have h6 : t₁ * e₂ < e₁ := (mul_lt_mul_iff_right₀ he₁).mp hprod
      calc
        0 < (e₁ - t₁ * e₂) * s ^ 2 := mul_pos (sub_pos.mpr h6) hs2
        _ = e₁ * s ^ 2 - t₁ * s ^ 2 * e₂ := by ring
    · rw [← ht]
      simpa only [zero_mul, sub_zero] using mul_pos he₁ hs2
  have h5 : 0 < Y * (s ^ 2 - e₁ * e₂) * (e₁ * s ^ 2 - t₁ * s ^ 2 * e₂) :=
    mul_pos (mul_pos hY (sub_pos.mpr hlt)) h4
  have h6 : e₁ * (Y * s ^ 4 - s ^ 3 * (1 + t₁ * N) * e₂ + t₁ * s ^ 2 * Y * e₂ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos he₁.le hGle
  exact (not_lt_of_ge (key2 ▸ h6)) h5

end DifferentialGeometry.Analysis
