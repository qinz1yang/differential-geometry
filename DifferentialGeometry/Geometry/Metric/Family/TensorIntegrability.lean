module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.Defs
public import DifferentialGeometry.Analysis.Integration.Measure.Family.TimeDerivative
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
public import DifferentialGeometry.Geometry.Operator.CovariantTensor

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

theorem normSq_metricNabla0S_integrable (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (Sfield : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) :
    Integrable (fun x : M => normSq0S (I := I) (g t) x 5
        (metricNabla0S (I := I) (g t) Sfield x))
      (riemannianMeasureFamily (I := I) (M := M) g t) := by
  rw [riemannianMeasureFamily_def]
  exact integrable_of_continuous_riemannianVolumeMeasure (I := I) (M := M) (g t)
    (DifferentialGeometry.Tensor0SBundle.normSq0S_cont (I := I) (M := M) (g t)
      (metricNabla0S (I := I) (g t) Sfield))

theorem inner_covDiv0SField_integrable (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (Sfield : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Uflux : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5) :
    Integrable (fun x : M => inner0S (I := I) (g t) x 4
        (covDiv0SField (I := I) (g t) Uflux x) (Sfield x))
      (riemannianMeasureFamily (I := I) (M := M) g t) := by
  rw [riemannianMeasureFamily_def]
  exact integrable_of_continuous_riemannianVolumeMeasure (I := I) (M := M) (g t)
    (DifferentialGeometry.Tensor0SBundle.inner0S_continuous (I := I) (g t)
      (covDiv0SField (I := I) (g t) Uflux) Sfield)

theorem inner_roughLap0SField_integrable (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (Sfield : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) :
    Integrable (fun x : M => inner0S (I := I) (g t) x 4
        (roughLap0SField (I := I) (g t) Sfield x) (Sfield x))
      (riemannianMeasureFamily (I := I) (M := M) g t) := by
  rw [riemannianMeasureFamily_def]
  exact integrable_of_continuous_riemannianVolumeMeasure (I := I) (M := M) (g t)
    (DifferentialGeometry.Tensor0SBundle.inner0S_continuous (I := I) (g t)
      (roughLap0SField (I := I) (g t) Sfield) Sfield)

theorem inner_metricNabla0S_integrable (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (Sfield : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Uflux : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5) :
    Integrable (fun x : M => inner0S (I := I) (g t) x 5
        (metricNabla0S (I := I) (g t) Sfield x) (Uflux x))
      (riemannianMeasureFamily (I := I) (M := M) g t) := by
  rw [riemannianMeasureFamily_def]
  exact integrable_of_continuous_riemannianVolumeMeasure (I := I) (M := M) (g t)
    (DifferentialGeometry.Tensor0SBundle.inner0S_continuous (I := I) (g t)
      (metricNabla0S (I := I) (g t) Sfield) Uflux)

end DifferentialGeometry.Geometry.Metric.Family
