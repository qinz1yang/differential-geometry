module

public import DifferentialGeometry.Topology.ThreeManifold.SmoothCutCapGraphSumRealization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurgeryEventRealization

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology (SphericalCutCapTransition)

variable {P Q D N : OrientedThreeStage.{u}} {a s : ℝ}

theorem SmoothCutCapTransition.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (hglue : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentGluing)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition X h).componentConnectedSumDecomposition :=
  SphericalCutCapTransition.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ hglue hcount

theorem SmoothCutCapTransition.graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (hglue : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentGluing)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition X h).graphSumRealization :=
  SphericalCutCapTransition.graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ hglue hcount

theorem SmoothCutCapTransition.sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hglue : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentGluing)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition X h).sphericalGraphSumRealization S :=
  SphericalCutCapTransition.sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ S hS hglue hcount

theorem SmoothCutCapTransition.componentConnectedSumDecomposition_of_cutComponentPieceGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hinj : ∀ C : ConnectedComponents P.toClosedOrientedManifold.Carrier,
      Function.Injective ((SphericalCutCapTransition.ofSmoothCutCapTransition X h).cappedFactor C))
    (hpiece : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentPieceGluing S)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition X h).componentConnectedSumDecomposition :=
  SphericalCutCapTransition.componentConnectedSumDecomposition_of_cutComponentPieceGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ S hS hinj hpiece hcount

namespace RetainedCoreEventData

end RetainedCoreEventData

end DifferentialGeometry.RicciFlow.Surgery.Topology
