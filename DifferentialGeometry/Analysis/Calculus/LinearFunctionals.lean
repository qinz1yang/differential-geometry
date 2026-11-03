module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_right_inverse_of_unit_vector
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (D : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) {r : ℝ} {w : E}
    (hw1 : r * B w w = 1) (hw : 3 / 4 < D w) :
    ∃ R : ℝ →L[ℝ] E, D.comp R = ContinuousLinearMap.id ℝ ℝ ∧
      ∀ t, Real.sqrt (r * B (R t) (R t)) ≤ 4 / 3 * ‖t‖ := by
  have hDw : 0 < D w := by linarith
  let R : ℝ →L[ℝ] E := (D w)⁻¹ • ContinuousLinearMap.toSpanSingleton ℝ w
  have hR_apply (t : ℝ) : R t = ((D w)⁻¹ * t) • w := by
    simp only [R, smul_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [smul_smul]
  refine ⟨R, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro t
    change D (R t) = t
    rw [hR_apply, map_smul, smul_eq_mul]
    field_simp [hDw.ne']
  · intro t
    have hB : r * B (R t) (R t) = ((D w)⁻¹ * t) ^ 2 := by
      rw [hR_apply]
      simp only [map_smul, smul_apply, smul_eq_mul]
      calc
        r * ((D w)⁻¹ * t * (((D w)⁻¹ * t) * B w w)) =
            ((D w)⁻¹ * t) ^ 2 * (r * B w w) := by ring
        _ = ((D w)⁻¹ * t) ^ 2 := by rw [hw1, mul_one]
    rw [hB, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hDw)]
    have hle : (D w)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ hDw (by norm_num)]
      linarith
    calc
      (D w)⁻¹ * |t| ≤ (4 / 3) * |t| := mul_le_mul_of_nonneg_right hle (abs_nonneg t)
      _ = 4 / 3 * ‖t‖ := by rw [Real.norm_eq_abs]

end DifferentialGeometry.Analysis
