import DifferentialGeometry.Topology.ThreeManifold.CutCapCutSphericalGraphSumRealization
import DifferentialGeometry.Topology.ThreeManifold.CutCapEventSumRealization
import DifferentialGeometry.Topology.ThreeManifold.CutCapSummandCountAbelianizationRank
import DifferentialGeometry.Topology.ThreeManifold.CutCapUncutCappingRealization
import DifferentialGeometry.Topology.ThreeManifold.SmoothCutCapGraphSumRealization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

end SphericalCutCapTransition

end DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology (SphericalCutCapTransition)

variable {P Q D N : OrientedThreeStage.{u}} {a s : ℝ}

namespace RetainedCoreEventData

theorem componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (R : RetainedCoreEventData P Q a s)
    (hglue : (SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutComponentGluing)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).componentConnectedSumDecomposition :=
  R.transition.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    R.completion hglue hcount

theorem graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (R : RetainedCoreEventData P Q a s)
    (hglue : (SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutComponentGluing)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).graphSumRealization :=
  R.transition.graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    R.completion hglue hcount

theorem sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (R : RetainedCoreEventData P Q a s)
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hglue : (SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutComponentGluing)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).sphericalGraphSumRealization S :=
  R.transition.sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    R.completion S hS hglue hcount

end RetainedCoreEventData

end DifferentialGeometry.RicciFlow.Surgery.Topology
