module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ReconstructionSlots
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.OrientedReconstruction

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

structure OrientedEventReconstruction {M Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M Q) where
  data : DifferentialGeometry.RicciFlow.Surgery.CutCapSumData E
  sourceComponent : data.Group ≃ ConnectedComponents M.Carrier
  comparison : (w : data.Group) → ClosedOrientedManifold.OrientedDiffeomorph
    (finiteConnectedSum ((data.factors w).map E.capped.component ++
      List.replicate (data.sphereProducts w)
        (sphereTwoTimesCircleLift.ulift.{0, u}))).toClosedOrientedManifold
    (M.component (sourceComponent w)).toClosedOrientedManifold
  map_eq : ∀ w x, data.reconstruct ((comparison w).val x).val = ⟨w, x⟩

namespace OrientedEventReconstruction
variable {M Q : ClosedOrientedManifold.{u} 3} {E : SphericalCutCapTransition M Q}

theorem target_slot_bijective (R : OrientedEventReconstruction E) :
    Function.Bijective (DifferentialGeometry.RicciFlow.Surgery.presentationComponentEquiv E ∘
      DifferentialGeometry.RicciFlow.Surgery.componentSlot R.data) :=
  DifferentialGeometry.RicciFlow.Surgery.target_slot_bijective R.data

end OrientedEventReconstruction
end DifferentialGeometry.Topology.ThreeManifold
