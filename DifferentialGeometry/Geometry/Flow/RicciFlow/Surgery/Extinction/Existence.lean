module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.ThroughSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Cutoff.UniformDebit

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology in
theorem exists_poincare_controlled_extinction
    (M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3)
    [SimplyConnectedSpace M.Carrier]
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) :
    Nonempty (PoincareControlledExtinction M g) := by
  have : SimplyConnectedSpace (OrientedThreeStage.ofClosedOrientedManifold M).Carrier :=
    inferInstanceAs (SimplyConnectedSpace M.Carrier)
  exact exists_poincare_controlled_extinction_of_uniformDebitSurgeryStepStrong
    (OrientedThreeStage.ofClosedOrientedManifold M) g
    (uniform_debit_surgery_step (OrientedThreeStage.ofClosedOrientedManifold M) g)
    (canonical_neighborhoods_through_surgery (OrientedThreeStage.ofClosedOrientedManifold M) g)

end DifferentialGeometry.RicciFlow.Surgery

end
