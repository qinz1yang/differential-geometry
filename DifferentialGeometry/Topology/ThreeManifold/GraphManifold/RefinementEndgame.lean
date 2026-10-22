import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RefinementEndgamePrime
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClassConsumers
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminalSplit
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFinal
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveMergeLedger
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationOrientedLoop
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksEndpoint
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationInitial
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalCoverEuler
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionWithTori

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem seifertRefinement_unconditional : SeifertRefinement.{u} :=
  seifertRefinement_of_elementarizeClosed_of_split_of_terminal
    (elementarizeClosed_of_elementarizeOnSubCollar Wiring.elementarizeOnSubCollar)
    (moveSplit_of_fibreFillingSphereSurgery (fibreFillingSphereSurgery_of_sideData
      fun _ E _ _ h hlin _ hT _ K a => E.exists_sideData_proved h hlin hT K a))
    moveTerminal'

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_geometric_decomposition_of_prime_rawGraphPresentation_of_closedTriangle
    (hC : ClosedTriangleBlockGeometry.{u})
    (P : ConnectedClosedOrientedManifold.{u} 3) (hP : IsPrime P)
    (G : RawGraphPresentation (NoCuts.carrier P)) :
    Nonempty (GeometricDecomposition P) :=
  exists_geometric_decomposition_of_prime_rawGraphPresentation_of_inputs
    seifertRefinement_unconditional hC
    (goodBlockUnionGeometry_unconditional filledPantsBlockGeometry hC) P hP G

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
