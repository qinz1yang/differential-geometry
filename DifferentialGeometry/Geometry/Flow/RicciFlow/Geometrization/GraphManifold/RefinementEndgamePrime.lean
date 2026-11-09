module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.PrimeStructureCappedSolidTori
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModel

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

theorem exists_prime_decomposition_of_rawGraphPresentation
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier M)) :
    ∃ D : PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (RawGraphPresentation (NoCuts.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_rawGraphPresentation_of_cappedSolidTori
    (fun _ E _ _ h hlin _ hT _ K a => E.exists_sideData h hlin hT K a) M G

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
