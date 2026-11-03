module

public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Exponential
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

theorem cusp_constant_sectional_curvature_of_fields
    (torusMetric : SmoothRiemannianMetric torusModel Topology.Torus)
    (torus_flat : ∀ (p : Topology.Torus) (v w : TangentSpace torusModel p),
      metricRm04StandardAt torusMetric p v w w v = 0)
    (metric : SmoothRiemannianMetric halfCollarModel (Topology.Torus × EuclideanHalfSpace 1))
    (metric_formula : ∀ (p : Topology.Torus × EuclideanHalfSpace 1)
      (v w : TangentSpace halfCollarModel p),
      metric.inner p v w = v.2 0 * w.2 0 +
        Real.exp (-p.2.val 0) * torusMetric.inner p.1 v.1 w.1)
    (p : Topology.Torus × EuclideanHalfSpace 1) (v w : TangentSpace halfCollarModel p) :
    metricRm04StandardAt metric p v w w v =
      -(1 / 4 : ℝ) * (metric.inner p v v * metric.inner p w w -
        metric.inner p v w ^ 2) := by
  have hmetric : metric = torusMetric.exponentialWarpedEnd (1 / 2) := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v' w'
    rw [metric_formula, SmoothRiemannianMetric.exponentialWarpedEnd_inner]
    norm_num
  subst hmetric
  rw [metricRm04StandardAt_exponentialWarpedEnd_sectional]
  erw [torus_flat]
  norm_num

end DifferentialGeometry.Geometry.Hyperbolic
