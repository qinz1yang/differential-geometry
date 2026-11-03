module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SquaredDistanceChart
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Surface.Recognition.CircleOpenMap
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Function Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Surface
open DifferentialGeometry.Geometry.FiniteSoul

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

end DifferentialGeometry.Geometry.Collapse
