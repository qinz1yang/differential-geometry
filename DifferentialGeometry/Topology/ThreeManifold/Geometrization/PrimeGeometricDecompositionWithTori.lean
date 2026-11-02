import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionWithToriProfile
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionWithToriTerminal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.HyperbolicPieceGroupFI
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.PrimeGeometricDecompositionWithToriTerminal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.GoodBlockUnionGeometry
import DifferentialGeometry.Topology.Manifold.ClosedOriented
import DifferentialGeometry.Topology.Manifold.InteriorAtlas
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Prime
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionGraph
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionZeroCut
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SmoothTorusReconstruction
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Statement
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Blocks
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Data
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Gluing
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Interfaces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsBlockGeometry
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationLedger
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationMoves
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationStage
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeSeifertNormalizationStep
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalUnionPrimeVertex
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandConditional
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

theorem exists_prime_geometric_decomposition_mixed_of_inputs
    (hMX : MixedMergeAbsorbExpansion.{u}) (hMS : MixedSplit.{u}) (hOS : OrientedSingleSphere.{u})
    (hRT : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (σ : MixedStage Q), σ.IsTerminal →
      σ.prot.Nonempty →
      (∀ k : σ.ProtSeam, ∀ t₀,
        Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus k.val) t₀)) →
      ∃ T : TorusPresentation.{u} (NoCuts.carrier Q), 0 < T.pairing.count ∧
        (∀ i, (T.pieceBoundaryTori i).incompressible) ∧
        ∀ i, (∃ g : T.cutCarrier.InteriorGeometry (T.components.piece i),
          letI := Manifold.interiorChartedSpace T.cutCarrier.model ∞
            (M := T.cutCarrier.pieceInterior (T.components.piece i))
          letI := Manifold.interiorIsManifold T.cutCarrier.model ∞
            (M := T.cutCarrier.pieceInterior (T.components.piece i))
          g.model = .hyperbolic) ∨
        ∃ (d : SeifertData) (B : SeifertBlock (componentCarrier T.cutCarrier T.components i) d),
          B.IsGoodBlock ∧ 0 < d.ports)
    (hInit : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (T₀ : TorusPresentation.{u} (NoCuts.carrier Q)),
      (∀ i, (∃ g : (componentCarrier T₀.cutCarrier T₀.components i).InteriorGeometry ⊤,
          letI := Manifold.interiorChartedSpace
            (componentCarrier T₀.cutCarrier T₀.components i).model ∞
            (M := (componentCarrier T₀.cutCarrier T₀.components i).pieceInterior ⊤)
          letI := Manifold.interiorIsManifold
            (componentCarrier T₀.cutCarrier T₀.components i).model ∞
            (M := (componentCarrier T₀.cutCarrier T₀.components i).pieceInterior ⊤)
          g.model = .hyperbolic) ∨
        Nonempty (RawGraphPresentation (componentCarrier T₀.cutCarrier T₀.components i))) →
      ∃ (σ : MixedStage Q) (e : Fin T₀.pairing.count ≃ σ.ProtSeam),
        ∀ j, Nonempty (CollarLedger Eq (T₀.seam j) (σ.toTorus.seam (e j).1)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hC : ClosedTriangleBlockGeometry.{u}) (hA : FilledPantsBlockGeometry.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (hinj : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : ∀ i : Fin D.components.count, PieceProfile D.carrier D.components i) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  obtain ⟨P, hseam, -, hprof⟩ := exists_initialStageInputs M D hinj pieces
  obtain ⟨σ, e, hL⟩ := hInit M P.presentation hprof
  obtain ⟨E⟩ := exists_terminalExpansion_of_moves hMX hMS hOS ⟨M, σ⟩
  exact exists_prime_geometric_decomposition_of_geometrizes
    (geometrizes_of_terminalExpansion hRT hnon hC hA ⟨M, σ⟩ E
      (stagePred_of_collarLedger P.presentation hseam σ e hL))

theorem geometrizes_mixed_of_inputs
    (hMX : MixedMergeAbsorbExpansion.{u}) (hMS : MixedSplit.{u}) (hOS : OrientedSingleSphere.{u})
    (hRT : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (σ : MixedStage Q), σ.IsTerminal →
      σ.prot.Nonempty →
      (∀ k : σ.ProtSeam, ∀ t₀,
        Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus k.val) t₀)) →
      ∃ T : TorusPresentation.{u} (NoCuts.carrier Q), 0 < T.pairing.count ∧
        (∀ i, (T.pieceBoundaryTori i).incompressible) ∧
        ∀ i, (∃ g : T.cutCarrier.InteriorGeometry (T.components.piece i),
          letI := Manifold.interiorChartedSpace T.cutCarrier.model ∞
            (M := T.cutCarrier.pieceInterior (T.components.piece i))
          letI := Manifold.interiorIsManifold T.cutCarrier.model ∞
            (M := T.cutCarrier.pieceInterior (T.components.piece i))
          g.model = .hyperbolic) ∨
        ∃ (d : SeifertData) (B : SeifertBlock (componentCarrier T.cutCarrier T.components i) d),
          B.IsGoodBlock ∧ 0 < d.ports)
    (hInit : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3)
      (T₀ : TorusPresentation.{u} (NoCuts.carrier Q)),
      (∀ i, (∃ g : (componentCarrier T₀.cutCarrier T₀.components i).InteriorGeometry ⊤,
          letI := Manifold.interiorChartedSpace
            (componentCarrier T₀.cutCarrier T₀.components i).model ∞
            (M := (componentCarrier T₀.cutCarrier T₀.components i).pieceInterior ⊤)
          letI := Manifold.interiorIsManifold
            (componentCarrier T₀.cutCarrier T₀.components i).model ∞
            (M := (componentCarrier T₀.cutCarrier T₀.components i).pieceInterior ⊤)
          g.model = .hyperbolic) ∨
        Nonempty (RawGraphPresentation (componentCarrier T₀.cutCarrier T₀.components i))) →
      ∃ (σ : MixedStage Q) (e : Fin T₀.pairing.count ≃ σ.ProtSeam),
        ∀ j, Nonempty (CollarLedger Eq (T₀.seam j) (σ.toTorus.seam (e j).1)))
    (hnon : ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (d : SeifertData)
      (B : SeifertBlock (NoCuts.carrier Q) d), d.ports = 0 → d.cones.length = 3 →
        d.orbChi ≤ 0 → ∃ p : B.presentation.components.piece (B.piece none), B.fibreClass p ≠ 1)
    (hC : ClosedTriangleBlockGeometry.{u}) (hA : FilledPantsBlockGeometry.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (hinj : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : ∀ i : Fin D.components.count, PieceProfile D.carrier D.components i) :
    Geometrizes M :=
  geometrizes_of_exists_prime_geometric_decomposition
    (exists_prime_geometric_decomposition_mixed_of_inputs hMX hMS hOS hRT hInit hnon hC hA
      M D hinj pieces)

theorem exists_prime_geometric_decomposition_of_forall_ne_graph
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (hinj : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : ∀ i : Fin D.components.count, PieceProfile D.carrier D.components i)
    (hyperbolic : ∀ i G, pieces i ≠ .graph G) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) :=
  exists_prime_geometric_decomposition_of_forall_hyperbolic_incompressible M D hinj fun i =>
    (pieces i).exists_hyperbolic_of_forall_ne_graph (hyperbolic i)

theorem exists_prime_geometric_decomposition_of_count_eq_zero_of_inputs
    (hP : GraphPrimeStructure.{u}) (hS : SeifertRefinement.{u})
    (hC : ClosedTriangleBlockGeometry.{u}) (hA : FilledPantsBlockGeometry.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (h : D.boundary.count = 0)
    (pieces : ∀ i : Fin D.components.count, PieceProfile D.carrier D.components i) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) :=
  exists_prime_geometric_decomposition_of_hyperbolicOrGraph_of_count_eq_zero_of_inputs hP hS hC
    (goodBlockUnionGeometry_of_filledPantsBlock_and_closedTriangleBlock hA hC) M D h fun i => (pieces i).toOr

end DifferentialGeometry.Topology.ThreeManifold
