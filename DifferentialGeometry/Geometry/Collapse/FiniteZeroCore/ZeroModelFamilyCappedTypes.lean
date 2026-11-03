module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Comparison.Toponogov.LowerSupportConvexity
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.Basic
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.StandardModel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.MetricGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

end DifferentialGeometry.Geometry.Collapse
