module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteHistory.Defs
public import DifferentialGeometry.Topology.ThreeManifold.CutCapSphericalGraphSumRealizationReduction

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

end SphericalCutCapTransition

namespace FiniteCutCapTrace

variable (T : FiniteCutCapTrace.{u})

end FiniteCutCapTrace

end DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Geometrization

universe u

open DifferentialGeometry.Topology (SphericalCutCapTransition)

theorem metricCutCapEvent_hsum_of_cutComponentGluing_of_cutCapSummandCountDetermined
    {M Q : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3} {a s : ℝ}
    (E : Surgery.MetricCutCapEvent M Q a s)
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hglue : E.transition.cutComponentGluing)
    (hcount : E.transition.cutCapSummandCountDetermined) :
    E.transition.sphericalGraphSumRealization S :=
  SphericalCutCapTransition.sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    E.transition S hS hglue hcount

theorem finiteSurgeryHistory_event_hsum_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (H : Surgery.FiniteSurgeryHistory.{u})
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hglue : ∀ i : Fin H.eventCount, (H.event i).transition.cutComponentGluing)
    (hcount : ∀ i : Fin H.eventCount, (H.event i).transition.cutCapSummandCountDetermined) :
    ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).sphericalGraphSumRealization S :=
  fun i => metricCutCapEvent_hsum_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (H.event i) S hS (hglue i) (hcount i)

end DifferentialGeometry.RicciFlow.Geometrization
