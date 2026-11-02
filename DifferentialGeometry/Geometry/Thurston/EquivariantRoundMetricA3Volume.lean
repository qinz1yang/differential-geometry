import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceEntropyContinuity
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Entropy

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Measure
open MeasureTheory Filter Topology Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

private local instance volumeMeasurable : MeasurableSpace M := borel M
private local instance volumeBorel : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
theorem surfaceEntropy_ge_of_ball (g : SmoothRiemannianMetric I M)
    (hpos : ∀ x, 0 < metricScalarAt g x) {B : Set M} (hB : MeasurableSet B) {c : ℝ} (hc : 0 < c)
    (hcB : ∀ y ∈ B, c ≤ metricScalarAt g y) (hcA : 1 ≤ c * surfaceArea g) :
    c * Real.log (c * surfaceArea g) * (riemannianVolumeMeasure I M g B).toReal - 1 ≤
      surfaceEntropy g := by
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hA : 0 < (riemannianVolumeMeasure I M g).real univ := by
    simpa only [surfaceArea] using surfaceArea_pos (I := I) (M := M) g
  have hRcont : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  have hfint : Integrable (metricScalarAt g) (riemannianVolumeMeasure I M g) :=
    hRcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hflogint : Integrable (fun x => metricScalarAt g x *
      Real.log (metricScalarAt g x * (riemannianVolumeMeasure I M g).real univ))
      (riemannianVolumeMeasure I M g) := by
    have hcont : Continuous (fun x => metricScalarAt g x *
        Real.log (metricScalarAt g x * (riemannianVolumeMeasure I M g).real univ)) :=
      hRcont.mul ((hRcont.mul continuous_const).log fun x =>
        (mul_pos (hpos x) hA).ne')
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := DifferentialGeometry.Analysis.Integration.Measure.integral_mul_log_ge_const_mul_log_mul_measure
    (μ := riemannianVolumeMeasure I M g) (instμ := hfin) (f := metricScalarAt g)
    hpos hfint hflogint hB hc hcB
    (by simpa only [surfaceArea] using hcA)
  simpa only [surfaceEntropy, surfaceArea] using h

end DifferentialGeometry.Geometry
