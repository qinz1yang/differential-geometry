import DifferentialGeometry.Geometry.Fibration.StageChainGaf07RowApplications
import DifferentialGeometry.Geometry.Fibration.StageChainGaf07RowDihedral
import DifferentialGeometry.Geometry.Fibration.StageChainGaf07RowStrong

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Dihedral

attribute [local instance] dihedralTinyMetricSpace

end Dihedral

end DifferentialGeometry.Geometry.Collapse
