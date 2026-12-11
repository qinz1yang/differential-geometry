module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.PrimeGeometricDecompositionWithTori
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalCoverEuler
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsBlockGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveMergeLedger
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationInitial
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationOrientedLoop
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalGroupedPresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RefinementEndgame

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

theorem exists_geometric_decomposition_of_prime_rawGraphPresentation_of_closedTriangle
    (hC : ClosedTriangleBlockGeometry.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3) (hP : IsPrime P)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P)) :
    Nonempty (GeometricDecomposition P) :=
  Seifert.exists_geometric_decomposition_of_prime_rawGraphPresentation_of_inputs
    GraphManifold.seifertRefinement hC
    (Seifert.goodBlockUnionGeometry_of_filledPantsBlock_and_closedTriangleBlock filledPantsBlockGeometry hC) P hP G

theorem exists_prime_geometric_decomposition_of_pieceProfile_of_inputs
    (hC : ClosedTriangleBlockGeometry.{u}) (hMS : MixedSplit.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : (i : Fin D.components.count) → PieceProfile D.carrier D.components i) :
    ∃ P : PrimeDecomposition M,
      ∀ i : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get i)) :=
  exists_prime_geometric_decomposition_mixed_of_inputs mx_moves hMS orientedSingleSphere
    relativeTerminal_to_blockPresentation initialMixedStage (fun Q d B hclosed hcones _ => closedTriangle_fibre_nontrivial Q d B hclosed hcones) hC
    filledPantsBlockGeometry M D incompressible pieces

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
