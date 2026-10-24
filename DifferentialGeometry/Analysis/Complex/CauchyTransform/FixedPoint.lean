import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.CompactConvergence
import DifferentialGeometry.Analysis.Complex.CauchyTransform.Disk
import DifferentialGeometry.Analysis.Complex.CauchyTransform.BoundedFixedPoint

set_option autoImplicit false
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.CauchyTransform

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem exists_integral_fixedPoint (a : ℂ) (R : ℝ) (hR : 0 < R)
    (A : C(closedBall a R, V →L[ℂ] V)) (hk : 4 * R * ‖A‖ < 1) :
    ∃ P : C(closedBall a R, V →L[ℂ] V),
      P = 1 + diskCauchyTransform a R hR (A * P) ∧
      ‖P - 1‖ ≤ (4 * R * ‖A‖) / (1 - 4 * R * ‖A‖) ∧
      ∀ z : closedBall a R, P z = 1 + (Real.pi : ℂ)⁻¹ •
        ∫ w : closedBall a R, ((z : ℂ) - (w : ℂ))⁻¹ • (A w * P w)
          ∂(volume.comap ((↑) : closedBall a R → ℂ)) := by
  have hcoef (P : C(closedBall a R, V →L[ℂ] V)) :
      boundedCoefficientCauchyTransform hR A
        A.continuous.stronglyMeasurable.aestronglyMeasurable (norm_nonneg A)
        (Eventually.of_forall fun w => A.norm_coe_le_norm w) P =
      diskCauchyTransform a R hR (A * P) := by
    ext z
    simp only [boundedCoefficientCauchyTransform_apply, diskCauchyTransform_apply,
      ContinuousMap.mul_apply]
  obtain ⟨P, hP, hn, hi⟩ :=
    exists_bounded_integral_fixedPoint a R hR A
      A.continuous.stronglyMeasurable.aestronglyMeasurable ‖A‖ (norm_nonneg A)
      (Eventually.of_forall fun w => A.norm_coe_le_norm w) hk
  refine ⟨P, ?_, hn, ?_⟩
  · simpa only [hcoef P] using hP
  · exact hi

theorem exists_unit_integral_fixedPoint (a : ℂ) (R : ℝ) (hR : 0 < R)
    (A : C(closedBall a R, V →L[ℂ] V)) (hk : 4 * R * ‖A‖ < 1 / 2) :
    ∃ P : C(closedBall a R, V →L[ℂ] V),
      P = 1 + diskCauchyTransform a R hR (A * P) ∧
      ‖P - 1‖ ≤ (4 * R * ‖A‖) / (1 - 4 * R * ‖A‖) ∧
      (∀ z : closedBall a R, IsUnit (P z)) ∧
      ∀ z : closedBall a R, P z = 1 + (Real.pi : ℂ)⁻¹ •
        ∫ w : closedBall a R, ((z : ℂ) - (w : ℂ))⁻¹ • (A w * P w)
          ∂(volume.comap ((↑) : closedBall a R → ℂ)) := by
  have hcoef (P : C(closedBall a R, V →L[ℂ] V)) :
      boundedCoefficientCauchyTransform hR A
        A.continuous.stronglyMeasurable.aestronglyMeasurable (norm_nonneg A)
        (Eventually.of_forall fun w => A.norm_coe_le_norm w) P =
      diskCauchyTransform a R hR (A * P) := by
    ext z
    simp only [boundedCoefficientCauchyTransform_apply, diskCauchyTransform_apply,
      ContinuousMap.mul_apply]
  obtain ⟨P, hP, hn, hunit, hi⟩ :=
    exists_unit_bounded_integral_fixedPoint a R hR A
      A.continuous.stronglyMeasurable.aestronglyMeasurable ‖A‖ (norm_nonneg A)
      (Eventually.of_forall fun w => A.norm_coe_le_norm w) hk
  refine ⟨P, ?_, hn, hunit, ?_⟩
  · simpa only [hcoef P] using hP
  · exact hi

end DifferentialGeometry.Analysis.CauchyTransform
