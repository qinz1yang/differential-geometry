module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Basic

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Integration

theorem abs_mul_weight_sq_le {alpha : Type*} [MeasurableSpace alpha]
    {A w P Q : alpha → ℝ} {Lambda epsilon : ℝ} (hLambda : 0 ≤ Lambda)
    (hepsilon : 0 < epsilon) (hw : ∀ x, 0 ≤ w x) (hA : ∀ x, |A x| ≤ Lambda) (x : alpha) :
    |2 * A x * w x * P x * Q x| ≤
      epsilon * w x * (P x) ^ 2 + (Lambda ^ 2 / epsilon) * w x * (Q x) ^ 2 := by
  have hw' : 0 ≤ w x := hw x
  have hA' : |A x| ≤ Lambda := hA x
  have hΛ : 0 ≤ Lambda := hLambda
  have habs : |2 * A x * w x * P x * Q x| =
      2 * |A x| * w x * |P x| * |Q x| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    rw [abs_of_nonneg hw', abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs]
  have hsquare : 0 ≤ (epsilon * |P x| - Lambda * |Q x|) ^ 2 := sq_nonneg _
  have hP2 : |P x| ^ 2 = (P x) ^ 2 := sq_abs _
  have hQ2 : |Q x| ^ 2 = (Q x) ^ 2 := sq_abs _
  have hscalar : 2 * Lambda * |P x| * |Q x| ≤
      epsilon * (P x) ^ 2 + (Lambda ^ 2 / epsilon) * (Q x) ^ 2 := by
    have heps_ne : epsilon ≠ 0 := ne_of_gt hepsilon
    field_simp [heps_ne]
    nlinarith [hsquare, hP2, hQ2, hΛ]
  have hstep1 : 2 * |A x| * w x * |P x| * |Q x| ≤
      2 * Lambda * w x * |P x| * |Q x| := by
    have hAw : |A x| * w x ≤ Lambda * w x :=
      mul_le_mul_of_nonneg_right hA' hw'
    have h2 : 2 * (|A x| * w x) * |P x| * |Q x| ≤
        2 * (Lambda * w x) * |P x| * |Q x| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAw (by norm_num : (0 : ℝ) ≤ 2))
          (abs_nonneg _))
        (abs_nonneg _)
    simpa only [mul_assoc] using h2
  have hstep2 : 2 * Lambda * w x * |P x| * |Q x| ≤
      epsilon * w x * (P x) ^ 2 + (Lambda ^ 2 / epsilon) * w x * (Q x) ^ 2 := by
    have hwScalar := mul_le_mul_of_nonneg_left hscalar hw'
    nlinarith [hwScalar]
  exact hstep1.trans hstep2

end DifferentialGeometry.Analysis.Integration
