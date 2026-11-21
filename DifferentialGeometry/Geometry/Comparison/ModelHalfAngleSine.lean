module

public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicLogShift
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicShiftRatio
public import DifferentialGeometry.Geometry.Comparison.EqualSideHalfAngle

@[expose] public section

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem sinh_half_eq_mul_sin_comparison_half {κ L c : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (hc : 0 ≤ c) (hcL : c ≤ 2 * L) :
    Real.sinh (Real.sqrt κ * c / 2) = Real.sinh (Real.sqrt κ * L) *
      Real.sin (comparisonAngleNegCurvature κ L L c / 2) := by
  have hθ := comparisonAngleNegCurvature_mem_Icc κ L L c
  have hs := Real.sin_sq_eq_half_sub (x := comparisonAngleNegCurvature κ L L c / 2)
  rw [show 2 * (comparisonAngleNegCurvature κ L L c / 2) = comparisonAngleNegCurvature κ L L c by ring] at hs
  have hsinh : 0 ≤ Real.sinh (Real.sqrt κ * L) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg κ) hL.le)
  have hsin : 0 ≤ Real.sin (comparisonAngleNegCurvature κ L L c / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  apply (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (by positivity)) (mul_nonneg hsinh hsin)).mp
  rw [mul_pow, hs, sinh_half_sq_eq_of_equal_comparison_sides hκ hL hc hcL]
  ring

theorem sin_half_mul_sinh_le_of_comparison_angle_lower_bound {κ L c θ : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (hc : 0 ≤ c) (hcL : c ≤ 2 * L)
    (hθ : 0 ≤ θ) (hangle : θ ≤ comparisonAngleNegCurvature κ L L c) :
    Real.sin (θ / 2) * Real.sinh (Real.sqrt κ * L) ≤ Real.sinh (Real.sqrt κ * c / 2) := by
  rw [sinh_half_eq_mul_sin_comparison_half hκ hL hc hcL, mul_comm (Real.sin _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sinh_nonneg_iff.mpr (by positivity))
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [(comparisonAngleNegCurvature_mem_Icc κ L L c).2]) (by linarith)

theorem sin_half_comparison_angle_lower_bound_of_shortening {κ L r c d θ : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hrL : r ≤ L)
    (hc : 0 ≤ c) (hcL : c ≤ 2 * L) (hd : 0 ≤ d) (hdr : d ≤ 2 * r)
    (htail : c - 2 * (L - r) ≤ d) (hθ : 0 < θ)
    (hangle : θ ≤ comparisonAngleNegCurvature κ L L c) :
    Real.sin (θ / 2) - ((Real.sin (θ / 2))⁻¹ - Real.sin (θ / 2)) /
      (Real.exp (2 * (Real.sqrt κ * r)) - 1) ≤
      Real.sin (comparisonAngleNegCurvature κ r r d / 2) := by
  have hL : 0 < L := hr.trans_le hrL
  have hθpi : θ ≤ Real.pi := hangle.trans (comparisonAngleNegCurvature_mem_Icc κ L L c).2
  have hq : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hhalf := sin_half_mul_sinh_le_of_comparison_angle_lower_bound hκ hL hc hcL hθ.le hangle
  have hshift := Real.add_log_le_of_mul_sinh_le hq (Real.sin_le_one _) hhalf
  have hsqrt : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hshort : Real.sqrt κ * r + Real.log (Real.sin (θ / 2)) ≤ Real.sqrt κ * d / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left htail hsqrt.le]
  have hB : 0 < Real.sqrt κ * r := mul_pos hsqrt hr
  have hsinh := Real.sinh_le_sinh.mpr hshort
  rw [sinh_half_eq_mul_sin_comparison_half hκ hr hd hdr] at hsinh
  rw [← Real.sinh_add_log_div_sinh hB hq]
  apply (div_le_iff₀ (Real.sinh_pos_iff.mpr hB)).mpr
  simpa only [mul_comm] using hsinh

end DifferentialGeometry.Geometry.Comparison.Toponogov
