import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesWithSmallSourceBuffer
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeChart
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBasesCore
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChart
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCoreSourceDistance

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

namespace BoundaryStageChainWithBounds

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
