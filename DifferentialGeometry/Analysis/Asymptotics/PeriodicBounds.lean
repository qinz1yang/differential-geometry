module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem sq_le_sq_sub_int_mul (ℓ u : ℝ) (hℓ : 0 < ℓ) (hu : |u| ≤ ℓ / 2) (n : ℤ) :
    u ^ 2 ≤ (u - n * ℓ) ^ 2 := by
  have h1 : |u| ≤ |u - n * ℓ| := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        exact_mod_cast this
      have h2 : |(n : ℝ) * ℓ| = |(n : ℝ)| * ℓ := by rw [abs_mul, abs_of_pos hℓ]
      have h3 : ℓ ≤ |(n : ℝ) * ℓ| := by
        rw [h2]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1 hℓ.le
      have h4 : |(n : ℝ) * ℓ| ≤ |u - n * ℓ| + |u| := by
        have ha := abs_sub_abs_le_abs_sub ((n : ℝ) * ℓ) u
        rw [abs_sub_comm ((n : ℝ) * ℓ) u] at ha
        linarith only [ha]
      linarith only [hu, h3, h4]
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg u) (abs_nonneg (u - n * ℓ))).2 h1

end DifferentialGeometry.Analysis
