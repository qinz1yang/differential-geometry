module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DifferentialGeometry.Analysis.Calculus

theorem abs_four_mul_sq_mul_sub_four_mul_mul_le
    {s R G K U P Q : ℝ} (hs : |s| ≤ R) (hR : 0 ≤ R)
    (hG : 0 ≤ G) (hU : 0 ≤ U)
    (hP : |P| ≤ G * Real.sqrt U) (hQ : |Q| ≤ K * U) :
    |4 * s ^ 2 * P - 4 * s * Q| ≤
      (1 + 2 * G * R ^ 2 + 4 * K * R) * U +
        (1 + 2 * G * R ^ 2) := by
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hsSq : s ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hs0 hR).2 hs
  have hsqrt : 0 ≤ Real.sqrt U := Real.sqrt_nonneg U
  have hsqrtSq : (Real.sqrt U) ^ 2 = U := Real.sq_sqrt hU
  have hsqrtYoung : 2 * Real.sqrt U ≤ U + 1 := by
    nlinarith [sq_nonneg (Real.sqrt U - 1)]
  calc
    |4 * s ^ 2 * P - 4 * s * Q| ≤
        |4 * s ^ 2 * P| + |4 * s * Q| := abs_sub _ _
    _ = 4 * s ^ 2 * |P| + 4 * |s| * |Q| := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg s)]
      norm_num
    _ ≤ 4 * R ^ 2 * (G * Real.sqrt U) + 4 * R * (K * U) := by
      gcongr
    _ ≤ (1 + 2 * G * R ^ 2 + 4 * K * R) * U +
        (1 + 2 * G * R ^ 2) := by
      nlinarith [mul_nonneg hG (sq_nonneg R)]

end DifferentialGeometry.Analysis.Calculus
