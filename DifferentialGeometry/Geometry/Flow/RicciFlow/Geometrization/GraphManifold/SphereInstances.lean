module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.PrimeStructureConsequences
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Sphere
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.SphereSummandConditional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.SphereSummandOccurrence

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

universe u

theorem exists_prime_decomposition_of_rawGraphPresentation_of_graphPrimeStructure
    (hS : GraphManifold.GraphPrimeStructure.{u}) (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    ∃ D : DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_rawGraphPresentation_of_structure hS
    GraphManifold.standardThreeSphereLiftRawGraphPresentation M G

theorem geometrizes_of_rawGraphPresentation_of_graphPrimeStructure
    (hS : GraphManifold.GraphPrimeStructure.{u})
    (hgeo : ∀ P : ConnectedClosedOrientedManifold.{u} 3, DifferentialGeometry.Topology.ThreeManifold.IsPrime P →
      Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P) →
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.GeometricDecomposition P))
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) : DifferentialGeometry.Topology.ThreeManifold.Geometrizes M :=
  geometrizes_of_rawGraphPresentation_of_structure hS
    GraphManifold.standardThreeSphereLiftRawGraphPresentation hgeo M G

theorem rawGraphPresentation_sphereSummand_of_graphPrimeStructure_of_occurrence
    (hS : GraphManifold.GraphPrimeStructure.{u}) (hO : GraphManifold.NonsphereFactorOccurrence.{u})
    {M P : ConnectedClosedOrientedManifold.{u} 3}
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P)
    (hP : DifferentialGeometry.Topology.ThreeManifold.IsPrime P) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P)) :=
  rawGraphPresentation_of_sphere_summand_of_structure_of_occurrence hS hO
    GraphManifold.standardThreeSphereLiftRawGraphPresentation G S hP

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
