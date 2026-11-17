module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem riemannianEDistOf_euclideanMetric [FiniteDimensional ℝ F] (x y : F) :
    riemannianEDistOf (I := 𝓘(ℝ, F)) (euclideanMetric (E := F)) x y = edist x y := by
  have hmetric : euclideanMetric (E := F) = Geometry.standardEuclideanMetric F := rfl
  rw [hmetric]
  exact Geometry.riemannianEDistOf_standardEuclideanMetric x y

theorem riemannianBallOf_euclideanMetric [FiniteDimensional ℝ F] (c : F) {r : ℝ} (hr : 0 < r) :
    riemannianBallOf (I := 𝓘(ℝ, F)) (euclideanMetric (E := F)) c r = Metric.ball c r := by
  ext x
  simp only [riemannianBallOf, Set.mem_ofPred_eq, Metric.mem_ball]
  rw [riemannianEDistOf_euclideanMetric, edist_dist]
  rw [ENNReal.ofReal_lt_ofReal_iff hr, dist_comm]

end DifferentialGeometry
