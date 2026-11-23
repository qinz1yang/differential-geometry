module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Hyperbolic

abbrev CuspHalfSpace := Topology.Torus × EuclideanHalfSpace 1

def cuspDepth : ℝ := 100

def cuspDomain : Set CuspHalfSpace := {p | p.2.val 0 < cuspDepth}

structure HyperbolicCusp where
  torusMetric : SmoothRiemannianMetric torusModel Topology.Torus
  torus_flat : ∀ (p : Topology.Torus) (v w : TangentSpace torusModel p),
    metricRm04StandardAt torusMetric p v w w v = 0
  metric : SmoothRiemannianMetric halfCollarModel CuspHalfSpace
  metric_formula : ∀ (p : CuspHalfSpace) (v w : TangentSpace halfCollarModel p),
    metric.inner p v w = v.2 0 * w.2 0 +
      Real.exp (-p.2.val 0) * torusMetric.inner p.1 v.1 w.1

end DifferentialGeometry.Geometry.Hyperbolic
