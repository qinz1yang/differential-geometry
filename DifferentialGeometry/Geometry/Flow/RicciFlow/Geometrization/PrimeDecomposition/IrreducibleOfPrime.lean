module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BallRecognition
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.CutCapExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition.Irreducible

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem isIrreducible_or_sphereTwoTimesCircle_of_isPrime
    {M : ConnectedClosedOrientedManifold.{u} 3} (hM : IsPrime M) :
    ThreeManifold.IsIrreducible M ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
        sphereTwoTimesCircleLift.ulift.{0, u}.toClosedOrientedManifold) ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
        sphereTwoTimesCircleLift.ulift.{0, u}.opposite.toClosedOrientedManifold) :=
  isIrreducible_or_orientedDiffeomorph_sphereTwoTimesCircle_of_isPrime sphereTubeExtension
    sphereSystemCapping capSideBallRecognition hM

end DifferentialGeometry.Topology.ThreeManifold
