module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Manifold.LinearModelChange
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric Function
open DifferentialGeometry.Manifold DifferentialGeometry.Topology
open DifferentialGeometry.Manifold.LinearModelChange
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "L" => EuclideanSpace.equiv (Fin 2) ℝ
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold
end DifferentialGeometry.Geometry.Collapse
