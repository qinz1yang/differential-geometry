import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopStageSlim
import DifferentialGeometry.Geometry.Fibration.StageChainPieces

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

namespace StageChainWithAdjustmentBound

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
