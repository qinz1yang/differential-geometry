import DifferentialGeometry.Geometry.Collapse.BoundaryScale.AnalyticData
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.LPA05WithCarrier
import DifferentialGeometry.Geometry.Collapse.LocalExport.ClosedMemberModel
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14DensityStaged
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14StagedSTG
import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardTypeApplications
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainEdpE
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainTransport74
import DifferentialGeometry.Geometry.Collapse.StrongEdgeTail
import DifferentialGeometry.Geometry.Collapse.ZeroModel.SolidTorusZeroModelApplications
import DifferentialGeometry.Geometry.Curvature.LocalPullback
import DifferentialGeometry.Geometry.Fibration.ActualCloudPlaneCoherenceApplications
import DifferentialGeometry.Geometry.Fibration.ActualStageChainBasesRow
import DifferentialGeometry.Geometry.Fibration.ActualStageChainChartCircleApplications
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEJAApplications
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEJAInhabitant
import DifferentialGeometry.Geometry.Fibration.ActualStageChainRowsInhabitant
import DifferentialGeometry.Geometry.Fibration.ActualStageChainZeroExclusionM1Applications
import DifferentialGeometry.Geometry.Fibration.ActualStageCloudBudget
import DifferentialGeometry.Geometry.Fibration.ActualStageFirstTestPP
import DifferentialGeometry.Geometry.Fibration.ActualStageMean
import DifferentialGeometry.Geometry.Fibration.ActualStageMeanInterior
import DifferentialGeometry.Geometry.Metric.LocalPullDistance
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyBallHandleCycleApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyL1NeckBox
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyL1StandardFacts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39CarrierTransportEmpty74
import DifferentialGeometry.Topology.VectorBundle.FrameTrivializationApplications
import DifferentialGeometry.Topology.VectorBundle.LineOrientedSurfaceRows
import DifferentialGeometry.Topology.VectorBundle.SphereBundleEndsApplications
import DifferentialGeometry.Topology.VectorBundle.UnitOrientation

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem ClosedModel.boundary_empty_R74 {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : ClosedModel W g) :
    W.model.boundary W.Carrier = ∅ := by
  rw [← M.ψ.image_boundary (by simp), ModelWithCorners.Boundaryless.boundary_eq_empty,
    image_empty]

def ClosedModel.cusp_R74 {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : ClosedModel W g) : CuspCores W (BoundaryTori.empty W) :=
  CuspCores.ofBoundaryEmpty74 M.boundary_empty_R74

theorem closedMember_cusp_R74 {W : CompactCarrier.{u}}
    (g : SmoothRiemannianMetric W.model W.Carrier) (h : ClosedMemberFacts W) :
    Nonempty (CuspCores W (BoundaryTori.empty W)) ∧
      ∀ M : ClosedModel W g,
        M.cusp_R74.ports = (CuspCores.ofBoundaryEmpty74 h.boundary_empty).ports :=
  ⟨⟨CuspCores.ofBoundaryEmpty74 h.boundary_empty⟩, fun _ => rfl⟩

end DifferentialGeometry.Geometry.Collapse
