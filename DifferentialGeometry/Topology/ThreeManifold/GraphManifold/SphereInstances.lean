import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeStructureConsequences
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Sphere
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandOccurrence

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

theorem rawGraphPresentation_sphereSummand_of_isPrime
    {M P : ConnectedClosedOrientedManifold.{u} 3} (hM : DifferentialGeometry.Topology.ThreeManifold.IsPrime M)
    (G : RawGraphPresentation (NoCuts.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P) :
    Nonempty (RawGraphPresentation (NoCuts.carrier P)) :=
  rawGraphPresentation_of_sphere_summand_of_isPrime
    standardThreeSphereLiftRawGraphPresentation hM G S

theorem exists_prime_decomposition_of_rawGraphPresentation_of_graphPrimeStructure
    (hS : GraphPrimeStructure.{u}) (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier M)) :
    ∃ D : DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (RawGraphPresentation (NoCuts.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_rawGraphPresentation_of_structure hS
    standardThreeSphereLiftRawGraphPresentation M G

theorem geometrizes_of_rawGraphPresentation_of_graphPrimeStructure
    (hS : GraphPrimeStructure.{u})
    (hgeo : ∀ P : ConnectedClosedOrientedManifold.{u} 3, DifferentialGeometry.Topology.ThreeManifold.IsPrime P →
      RawGraphPresentation (NoCuts.carrier P) →
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.GeometricDecomposition P))
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier M)) : DifferentialGeometry.Topology.ThreeManifold.Geometrizes M :=
  geometrizes_of_rawGraphPresentation_of_structure hS
    standardThreeSphereLiftRawGraphPresentation hgeo M G

theorem rawGraphPresentation_sphereSummand_of_graphPrimeStructure_of_unique
    (hS : GraphPrimeStructure.{u}) (hU : PrimeDecompositionUnique.{u})
    {M P : ConnectedClosedOrientedManifold.{u} 3}
    (G : RawGraphPresentation (NoCuts.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P)
    (hP : DifferentialGeometry.Topology.ThreeManifold.IsPrime P) :
    Nonempty (RawGraphPresentation (NoCuts.carrier P)) :=
  rawGraphPresentation_of_sphere_summand_of_structure_of_unique hS hU
    standardThreeSphereLiftRawGraphPresentation G S hP

theorem rawGraphPresentation_sphereSummand_of_graphPrimeStructure_of_occurrence
    (hS : GraphPrimeStructure.{u}) (hO : NonsphereFactorOccurrence.{u})
    {M P : ConnectedClosedOrientedManifold.{u} 3}
    (G : RawGraphPresentation (NoCuts.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P)
    (hP : DifferentialGeometry.Topology.ThreeManifold.IsPrime P) :
    Nonempty (RawGraphPresentation (NoCuts.carrier P)) :=
  rawGraphPresentation_of_sphere_summand_of_structure_of_occurrence hS hO
    standardThreeSphereLiftRawGraphPresentation G S hP

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
