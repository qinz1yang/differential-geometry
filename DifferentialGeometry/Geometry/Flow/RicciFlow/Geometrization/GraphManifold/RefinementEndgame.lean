import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionWithTori
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalCoverEuler
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsBlockGeometry
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveMergeLedger
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModel
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminalSplit
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationInitial
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationOrientedLoop
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalGroupedPresentation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RefinementEndgame
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.Interfaces
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.TorusMappingClassConsumers

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_geometric_decomposition_of_prime_rawGraphPresentation_of_closedTriangle
    (hC : ClosedTriangleBlockGeometry.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3) (hP : IsPrime P)
    (G : RawGraphPresentation (NoCuts.carrier P)) :
    Nonempty (GeometricDecomposition P) :=
  exists_geometric_decomposition_of_prime_rawGraphPresentation_of_inputs
    seifertRefinement hC
    (goodBlockUnionGeometry_of_filledPantsBlock_and_closedTriangleBlock filledPantsBlockGeometry hC) P hP G

theorem exists_prime_geometric_decomposition_of_pieceProfile_of_inputs
    (hC : ClosedTriangleBlockGeometry.{u}) (hMS : MixedSplit.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : (i : Fin D.components.count) → PieceProfile D.carrier D.components i) :
    ∃ P : PrimeDecomposition M,
      ∀ i : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get i)) :=
  exists_prime_geometric_decomposition_mixed_of_inputs mx_moves hMS orientedSingleSphere
    relativeTerminal_to_blockPresentation initialMixedStage closedTriangle_fibre_nontrivial hC
    filledPantsBlockGeometry M D incompressible pieces

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
