import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OppositeSumOrientation

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

universe u

theorem connectedSum_opposite (X Y : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum X Y).opposite.toClosedOrientedManifold
      (connectedSum X.opposite Y.opposite).toClosedOrientedManifold) :=
  connectedSumOpposite_holds X Y

end DifferentialGeometry.Topology
