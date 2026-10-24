import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCarrierWitnessesBFZD
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroProducerIdx
import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroSublevelTypesCarrierBFZD

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.MetricGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

end DifferentialGeometry.Geometry.Collapse
