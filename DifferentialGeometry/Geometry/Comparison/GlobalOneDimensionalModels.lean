import DifferentialGeometry.Geometry.Comparison.CompactRecognition
import DifferentialGeometry.Geometry.Comparison.NoncompactRecognition
import DifferentialGeometry.Geometry.Comparison.CurvatureWeakening
import DifferentialGeometry.Geometry.Comparison.LocalUnitComparisonClassification

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

theorem exists_pointed_one_dimensional_model
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hcomp : fourPointComparison 0 (univ : Set X))
    (hdim : dimH (univ : Set X) ≤ 1) (p : X) :
    (∃ e : X ≃ᵢ EuclideanSpace ℝ (Fin 0), e p = 0) ∨
    (∃ e : X ≃ᵢ ℝ, e p = 0) ∨
    (∃ a : ℝ, 0 ≤ a ∧ ∃ e : X ≃ᵢ Ici (0 : ℝ), (e p : ℝ) = a) ∨
    (∃ L : ℝ, 0 < L ∧ ∃ a ∈ Icc (0 : ℝ) L, ∃ e : X ≃ᵢ Icc (0 : ℝ) L,
      (e p : ℝ) = a) ∨
    (∃ L : ℝ, 0 < L ∧ ∃ e : X ≃ᵢ AddCircle L, e p = 0) := by
  exact (pointed_one_dimensional_model_of_local_unit_comparison hcurves
    (fun z => ⟨univ, isOpen_univ, hcomp.of_zero (by norm_num), mem_univ z⟩) hdim p)

end DifferentialGeometry.Geometry.Comparison.Toponogov
