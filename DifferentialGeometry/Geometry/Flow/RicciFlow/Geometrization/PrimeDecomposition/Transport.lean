module

public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Transport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.SphereExample

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition

universe u v

theorem isPrime_standardThreeSphereLift : ThreeManifold.IsPrime standardThreeSphereLift.{u} := by
  have : SimplyConnectedSpace standardThreeSphere.Carrier :=
    inferInstanceAs (SimplyConnectedSpace SphereThree)
  have : SimplyConnectedSpace standardThreeSphereLift.{u}.Carrier :=
    Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace
  exact isPrime_of_simplyConnected _

def standardThreeSphereLiftPrimeDecomposition :
    ThreeManifold.PrimeDecomposition standardThreeSphereLift.{u} :=
  ThreeManifold.PrimeDecomposition.ofIsPrime _ isPrime_standardThreeSphereLift

theorem standardThreeSphereLiftPrimeDecomposition_factors :
    standardThreeSphereLiftPrimeDecomposition.{u}.factors = [standardThreeSphereLift.{u}] :=
  rfl

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition
