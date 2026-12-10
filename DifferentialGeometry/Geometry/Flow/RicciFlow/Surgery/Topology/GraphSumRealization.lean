module

public import DifferentialGeometry.Topology.ThreeManifold.SmoothCutCapGraphSumRealization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurgeryEventRealization

public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology (SphericalCutCapTransition)

variable {P Q D N : EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (hglue : (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentGluing)
    (hcount : (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).componentConnectedSumDecomposition :=
  SphericalCutCapTransition.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ hglue hcount

theorem graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (hglue : (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentGluing)
    (hcount : (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).graphSumRealization :=
  SphericalCutCapTransition.graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ hglue hcount

theorem sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hglue : (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentGluing)
    (hcount : (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).sphericalGraphSumRealization S :=
  SphericalCutCapTransition.sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ S hS hglue hcount

theorem componentConnectedSumDecomposition_of_cutComponentPieceGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hinj : ∀ C : ConnectedComponents P.toClosedOrientedManifold.Carrier,
      Function.Injective ((SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).cappedFactor C))
    (hpiece : (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentPieceGluing S)
    (hcount : (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition X h).componentConnectedSumDecomposition :=
  SphericalCutCapTransition.componentConnectedSumDecomposition_of_cutComponentPieceGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ S hS hinj hpiece hcount

namespace RetainedCoreEventData
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

end RetainedCoreEventData

end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
