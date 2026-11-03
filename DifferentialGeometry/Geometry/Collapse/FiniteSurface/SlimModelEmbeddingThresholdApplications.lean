module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Metric.Approximation.BufferedImageContainment
public import DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric WithLp Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.MetricGeometry

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local instance nezero_finrank_euclidean_three_slimModelEmbedding :
    NeZero (Module.finrank ℝ E3) :=
  ⟨by rw [finrank_euclideanSpace_fin]; decide⟩

universe u w

end DifferentialGeometry.Geometry.Collapse
