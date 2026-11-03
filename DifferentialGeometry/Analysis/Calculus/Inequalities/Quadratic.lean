module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem quadratic_add_linear_le_of_abs_bounds
    {d r h p q s R K C N V Q W : ℝ}
    (hd : d ≤ W ^ 2) (hr : |r| ≤ K * Q ^ 2 * V ^ 2)
    (hh : |h| ≤ C * Q ^ 2)
    (hp : |p| ≤ N * V * Q ^ 2) (hq : |q| ≤ N * V * Q ^ 2)
    (hs : |s| ≤ R) :
    (1 / 2 : ℝ) * (d - r) + s ^ 2 * h + s * (p - q - q) ≤
      (1 / 2 : ℝ) * (W ^ 2 + K * Q ^ 2 * V ^ 2) +
        R ^ 2 * C * Q ^ 2 + 3 * R * N * V * Q ^ 2 := by
  have hR : 0 ≤ R := (abs_nonneg s).trans hs
  have hsq : s ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hcurv : d - r ≤ W ^ 2 + K * Q ^ 2 * V ^ 2 := by
    linarith [neg_le_abs r]
  have hhess : s ^ 2 * h ≤ R ^ 2 * C * Q ^ 2 := by
    calc
      s ^ 2 * h ≤ s ^ 2 * (C * Q ^ 2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self h).trans hh) (sq_nonneg s)
      _ ≤ R ^ 2 * (C * Q ^ 2) :=
        mul_le_mul_of_nonneg_right hsq ((abs_nonneg h).trans hh)
      _ = R ^ 2 * C * Q ^ 2 := by ring
  have hdiff : |p - q - q| ≤ 3 * N * V * Q ^ 2 := by
    calc
      |p - q - q| ≤ |p - q| + |q| := abs_sub _ _
      _ ≤ (|p| + |q|) + |q| := _root_.add_le_add (abs_sub p q) (le_refl |q|)
      _ ≤ 3 * N * V * Q ^ 2 := by linarith
  have hdric : s * (p - q - q) ≤ 3 * R * N * V * Q ^ 2 := by
    calc
      s * (p - q - q) ≤ |s * (p - q - q)| := le_abs_self _
      _ = |s| * |p - q - q| := abs_mul _ _
      _ ≤ R * (3 * N * V * Q ^ 2) :=
        mul_le_mul hs hdiff (abs_nonneg _) hR
      _ = 3 * R * N * V * Q ^ 2 := by ring
  linarith

end DifferentialGeometry.Analysis
