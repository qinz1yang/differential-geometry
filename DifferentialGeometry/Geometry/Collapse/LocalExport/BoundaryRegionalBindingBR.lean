import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLevelMargins
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalBinding
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalFamilyBR

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Bundle Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

section Binding

end Binding

end DifferentialGeometry.Geometry.Collapse
