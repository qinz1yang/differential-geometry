import DifferentialGeometry.Analysis.Elliptic.MetricExtension
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
import DifferentialGeometry.Geometry.Metric.Pullback.Gram

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem gramOnEuclid_pullback
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : ContMDiff I J ∞ f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x))
    (α : M) {y : EuclN}
    (hy : y ∈ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    gramOnEuclid (I := I) (g.pullback f hf himm) α i j y =
      pullbackMetricCoefficients g
        (fun z => f ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simpa only [gramOnEuclid] using
    DifferentialGeometry.Geometry.Metric.chartGramMatrix_pullback g f hf himm α hy i j

end DifferentialGeometry.Analysis.Laplacian.MetricExtension
