import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Analysis.Integration.Entropy.MulLogMinimum

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

open Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

section FiniteMeasure

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable [OpensMeasurableSpace α] [CompactSpace α] [Nonempty α]

theorem entropy_minimum_and_eq_iff_constant
    (μ : Measure α) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {R : α → Real} (hRcont : Continuous R) (hRnonneg : ∀ x, 0 ≤ R x) :
    let A := μ.real Set.univ
    let C := ∫ x, R x ∂μ
    let N := ∫ x, R x * Real.log (R x * A) ∂μ
    C * Real.log C ≤ N ∧ (N = C * Real.log C ↔ ∃ c : Real, ∀ x, R x = c) := by
  exact MeasureTheory.integral_mul_log_ge_mul_log_integral μ hRcont hRnonneg

end FiniteMeasure

section MetricScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [T2Space M] [CompactSpace M] [Nonempty M]

local instance surfaceEntropyMeasurable : MeasurableSpace M := borel M
local instance surfaceEntropyBorel : BorelSpace M := ⟨rfl⟩

theorem surfaceEntropy_minimum
    (g : SmoothRiemannianMetric I M)
    (hpositive : ∀ x : M, 0 < metricScalarAt (I := I) g x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let R := fun x : M => metricScalarAt (I := I) g x
    let A := μ.real Set.univ
    let C := ∫ x, R x ∂μ
    let N := ∫ x, R x * Real.log (R x * A) ∂μ
    C * Real.log C ≤ N ∧
      (N = C * Real.log C ↔ ∃ c : Real, ∀ x, metricScalarAt (I := I) g x = c) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let : μ.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  exact MeasureTheory.integral_mul_log_ge_mul_log_integral μ
    (metricScalar_smooth g).continuous (fun x => (hpositive x).le)

end MetricScalar

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
