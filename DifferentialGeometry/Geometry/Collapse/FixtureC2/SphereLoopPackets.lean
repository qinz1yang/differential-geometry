import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopCentres
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopRank
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopSlimCentre
import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14ZeroTypes
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FixtureC2.SphereLoopSlimCentre
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopCover
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopRechart
import DifferentialGeometry.Geometry.Collapse.Inhabitants.SlimSphere
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.Manifold.Orientation

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop
attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Packets

end Packets

end DifferentialGeometry.Geometry.Collapse
