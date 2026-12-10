module

public import DifferentialGeometry.Topology.ThreeManifold.SmoothCutCapGraphSumRealization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GraphSumRealization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation

public section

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

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

namespace RetainedCoreEventData

theorem componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (R : RetainedCoreEventData P Q a s)
    (hglue : (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutComponentGluing)
    (hcount : (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutCapSummandCountDeterminedOnCutComponents) :
    (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).componentConnectedSumDecomposition :=
  R.transition.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    R.completion hglue hcount

theorem graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (R : RetainedCoreEventData P Q a s)
    (hglue : (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutComponentGluing)
    (hcount : (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutCapSummandCountDeterminedOnCutComponents) :
    (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).graphSumRealization :=
  R.transition.graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    R.completion hglue hcount

theorem sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (R : RetainedCoreEventData P Q a s)
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hglue : (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutComponentGluing)
    (hcount : (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).cutCapSummandCountDeterminedOnCutComponents) :
    (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition R.transition R.completion).sphericalGraphSumRealization S :=
  R.transition.sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    R.completion S hS hglue hcount

end RetainedCoreEventData

end DifferentialGeometry.RicciFlow.Surgery.Topology
