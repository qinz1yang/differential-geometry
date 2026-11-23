module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.Defs
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.Collapse.Parameters

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Manifold Set MeasureTheory DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure ClosedMemberFacts (W : CompactCarrier.{u}) : Prop where
  boundary_empty : W.model.boundary W.Carrier = ∅
  connected : ConnectedSpace W.Carrier

structure ClosedModel (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) where
  X : Type
  [mX : MetricSpace X]
  [cX : ChartedSpace E3 X]
  [sX : IsManifold 𝓘(ℝ, E3) ∞ X]
  [kX : CompactSpace X]
  ψ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier
  gX : SmoothRiemannianMetric 𝓘(ℝ, E3) X
  metric_eq : gX = Diffeomorph.pullbackMetricCross g ψ
  hmetric : ∀ a b : X, riemannianEDistOf gX a b = ENNReal.ofReal (dist a b)

attribute [instance] ClosedModel.mX ClosedModel.cX ClosedModel.sX ClosedModel.kX

end DifferentialGeometry.Geometry.Boundary
