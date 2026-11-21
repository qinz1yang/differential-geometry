module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OppositeSumOrientation
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.AssociativeFlattening
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedLaws

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

universe u

theorem binaryConnectedSumLaws_holds : binaryConnectedSumLaws.{u} :=
  binaryConnectedSumLaws_of_unit_assoc_comm_transport sphereUnitLaws_holds
    connectedSumCommutative_holds connectedSumAssociative_holds
    connectedSumOrientedTransport_holds

theorem connectedSumLaws_holds : connectedSumLaws.{u} :=
  connectedSumLaws_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds

theorem connectedSum_sphere_left (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum standardThreeSphereLift.{u} M).toClosedOrientedManifold
      M.toClosedOrientedManifold) :=
  connectedSum_sphere_left_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds M

theorem finiteConnectedSum_opposite (L : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).opposite.toClosedOrientedManifold
      (finiteConnectedSum
        (L.map ConnectedClosedOrientedManifold.opposite)).toClosedOrientedManifold) :=
  finiteConnectedSum_opposite_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds
    connectedSumOpposite_holds L

end DifferentialGeometry.Topology
