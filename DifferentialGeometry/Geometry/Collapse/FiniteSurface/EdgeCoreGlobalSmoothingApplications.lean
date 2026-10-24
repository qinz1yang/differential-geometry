import DifferentialGeometry.Geometry.Collapse.EdgeModelFibreDisk
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EdgeCoreGlobalSmoothing

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Function Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology DifferentialGeometry.Manifold.RegularLevel

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

end DifferentialGeometry.Geometry.Collapse
