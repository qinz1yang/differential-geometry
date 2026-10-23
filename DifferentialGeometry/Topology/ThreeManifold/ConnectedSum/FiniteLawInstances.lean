import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OppositeSumOrientation
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedLawsAssembly
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteCongruence

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

universe u

theorem connectedSum_sphere_left (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum standardThreeSphereLift.{u} M).toClosedOrientedManifold
      M.toClosedOrientedManifold) :=
  connectedSum_sphere_left_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds M

theorem connectedSum_sphere_right (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum M standardThreeSphereLift.{u}).toClosedOrientedManifold
      M.toClosedOrientedManifold) :=
  connectedSum_sphere_right_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds M



theorem finiteConnectedSum_opposite (L : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).opposite.toClosedOrientedManifold
      (finiteConnectedSum
        (L.map ConnectedClosedOrientedManifold.opposite)).toClosedOrientedManifold) :=
  finiteConnectedSum_opposite_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds
    connectedSumOpposite_holds L

end DifferentialGeometry.Topology
