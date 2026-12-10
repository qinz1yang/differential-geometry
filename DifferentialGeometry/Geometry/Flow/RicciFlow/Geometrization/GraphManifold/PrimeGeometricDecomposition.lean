module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySph
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSplit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.RefinementEndgame

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

theorem exists_geometric_decomposition_of_prime_rawGraphPresentation
    (P : ConnectedClosedOrientedManifold.{u} 3) (hP : IsPrime P)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P)) :
    Nonempty (GeometricDecomposition P) :=
  exists_geometric_decomposition_of_prime_rawGraphPresentation_of_closedTriangle
    GraphManifold.Seifert.closedTriangleBlockGeometry P hP G

theorem exists_prime_geometric_decomposition_of_pieceProfile
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : (i : Fin D.components.count) → PieceProfile D.carrier D.components i) :
    ∃ P : PrimeDecomposition M,
      ∀ i : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get i)) :=
  exists_prime_geometric_decomposition_of_pieceProfile_of_inputs
    GraphManifold.Seifert.closedTriangleBlockGeometry mixedSplit M D incompressible pieces

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
