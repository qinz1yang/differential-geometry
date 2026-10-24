import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RefinementEndgame
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySph
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSplit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.RefinementEndgame
import DifferentialGeometry.Topology.Manifold.ClosedOriented
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Prime
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionWithToriProfile
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SmoothTorusReconstruction
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Statement
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_geometric_decomposition_of_prime_rawGraphPresentation
    (P : ConnectedClosedOrientedManifold.{u} 3) (hP : IsPrime P)
    (G : RawGraphPresentation (NoCuts.carrier P)) :
    Nonempty (GeometricDecomposition P) :=
  exists_geometric_decomposition_of_prime_rawGraphPresentation_of_closedTriangle
    ClosedTriangle.closedTriangleBlockGeometry P hP G

theorem exists_prime_geometric_decomposition_of_pieceProfile
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : (i : Fin D.components.count) → PieceProfile D.carrier D.components i) :
    ∃ P : PrimeDecomposition M,
      ∀ i : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get i)) :=
  exists_prime_geometric_decomposition_of_pieceProfile_of_inputs
    ClosedTriangle.closedTriangleBlockGeometry mixedSplit M D incompressible pieces

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
