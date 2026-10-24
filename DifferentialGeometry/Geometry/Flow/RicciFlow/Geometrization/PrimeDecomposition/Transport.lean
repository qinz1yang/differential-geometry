import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereExample
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Transport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.SphereExample

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v

theorem isPrime_standardThreeSphereLift : IsPrime standardThreeSphereLift.{u} := by
  have : SimplyConnectedSpace standardThreeSphere.Carrier :=
    inferInstanceAs (SimplyConnectedSpace SphereThree)
  have : SimplyConnectedSpace standardThreeSphereLift.{u}.Carrier :=
    Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace
  exact isPrime_of_simplyConnected _

def standardThreeSphereLiftPrimeDecomposition :
    PrimeDecomposition standardThreeSphereLift.{u} :=
  PrimeDecomposition.ofIsPrime _ isPrime_standardThreeSphereLift

theorem standardThreeSphereLiftPrimeDecomposition_factors :
    standardThreeSphereLiftPrimeDecomposition.{u}.factors = [standardThreeSphereLift.{u}] :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold
