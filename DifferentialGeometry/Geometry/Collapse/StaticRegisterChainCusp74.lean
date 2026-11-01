import DifferentialGeometry.Geometry.Collapse.BoundaryScale.AnalyticData
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.ZeroModelFamilyWithCarrier
import DifferentialGeometry.Geometry.Collapse.LocalExport.ClosedMemberModel
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14DensityStaged
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14StagedSTG
import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardTypeApplications
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdpE
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainTransport74
import DifferentialGeometry.Geometry.Collapse.StrongEdgeTail
import DifferentialGeometry.Geometry.Collapse.ZeroModel.SolidTorusZeroModel
import DifferentialGeometry.Geometry.Curvature.LocalPullback
import DifferentialGeometry.Geometry.Fibration.CloudPlaneCoherenceApplications
import DifferentialGeometry.Geometry.Fibration.StageChainBasesRow
import DifferentialGeometry.Geometry.Fibration.StageChainChartCircleApplications
import DifferentialGeometry.Geometry.Fibration.StageChainEJAApplications
import DifferentialGeometry.Geometry.Fibration.StageChainEJAInhabitant
import DifferentialGeometry.Geometry.Fibration.StageChainRowsInhabitant
import DifferentialGeometry.Geometry.Fibration.StageChainZeroExclusionM1Applications
import DifferentialGeometry.Geometry.Fibration.StageCloudBudget
import DifferentialGeometry.Geometry.Fibration.StageFirstPruning
import DifferentialGeometry.Geometry.Fibration.StageFirstTest
import DifferentialGeometry.Geometry.Fibration.StageMean
import DifferentialGeometry.Geometry.Fibration.StageMeanInterior
import DifferentialGeometry.Geometry.Metric.LocalPullDistance
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BallHandleCycle
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NeckBox
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1StandardFacts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportEmpty74
import DifferentialGeometry.Topology.VectorBundle.FrameTrivializationApplications
import DifferentialGeometry.Topology.VectorBundle.LineOrientedSurfaceRows
import DifferentialGeometry.Topology.VectorBundle.SphereBundleEndsApplications
import DifferentialGeometry.Topology.VectorBundle.UnitOrientation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BallHandleCycleOfBallAndHandle
import DifferentialGeometry.Topology.VectorBundle.CircleBase.SolidTorusZeroModelApplications
import DifferentialGeometry.Geometry.Fibration.StageFirstTestPP

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem ClosedModel.boundary_empty {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : ClosedModel W g) :
    W.model.boundary W.Carrier = ∅ := by
  rw [← M.ψ.image_boundary (by simp), ModelWithCorners.Boundaryless.boundary_eq_empty,
    image_empty]

def ClosedModel.cusp {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : ClosedModel W g) : CuspCores W (BoundaryTori.empty W) :=
  CuspCores.ofBoundaryEmpty74 M.boundary_empty

theorem closedMember_cusp {W : CompactCarrier.{u}}
    (g : SmoothRiemannianMetric W.model W.Carrier) (h : ClosedMemberFacts W) :
    Nonempty (CuspCores W (BoundaryTori.empty W)) ∧
      ∀ M : ClosedModel W g,
        M.cusp.ports = (CuspCores.ofBoundaryEmpty74 h.boundary_empty).ports :=
  ⟨⟨CuspCores.ofBoundaryEmpty74 h.boundary_empty⟩, fun _ => rfl⟩

end DifferentialGeometry.Geometry.Collapse
