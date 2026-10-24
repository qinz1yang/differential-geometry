import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EdgeCoreBinding
import DifferentialGeometry.Topology.Manifold.ModelChange.ContinuousLinearEquiv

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
