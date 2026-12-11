module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.PrimeStructureCappedSolidTori
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModel

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

universe u

theorem exists_prime_decomposition_of_rawGraphPresentation
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    ∃ D : PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_rawGraphPresentation_of_cappedSolidTori
    (fun _ E _ _ h hlin _ hT _ K a => E.exists_sideData h hlin hT K a) M G

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
