module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
open scoped InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Geometry

theorem eq_sqrt_one_sub_sq_smul_add_inner_smul_of_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e x : E}
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    x = Real.sqrt (1 - (⟪x, e⟫_ℝ) ^ 2) •
      (‖x - ⟪x, e⟫_ℝ • e‖⁻¹ • (x - ⟪x, e⟫_ℝ • e)) + ⟪x, e⟫_ℝ • e := by
  set h : ℝ := ⟪x, e⟫_ℝ
  set u : E := x - h • e
  have hu_sq : ‖u‖ ^ 2 = 1 - h ^ 2 := by
    dsimp only [u]
    rw [norm_sub_sq_real]
    simp [h, he, hx, inner_smul_right, norm_smul, sq_abs]
    ring
  have hsqrt : Real.sqrt (1 - h ^ 2) = ‖u‖ := by
    rw [← hu_sq, Real.sqrt_sq (norm_nonneg u)]
  by_cases hu : u = 0
  · have hxeq : x = h • e := sub_eq_zero.mp (by simpa [u] using hu)
    rw [hxeq]
    simp [u, hu]
  · have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hcoef : Real.sqrt (1 - h ^ 2) * ‖u‖⁻¹ = 1 := by
      rw [hsqrt]
      exact mul_inv_cancel₀ hnorm_ne
    change x = Real.sqrt (1 - h ^ 2) • (‖u‖⁻¹ • u) + h • e
    rw [smul_smul, hcoef, one_smul]
    dsimp only [u]
    abel

end DifferentialGeometry.Geometry
