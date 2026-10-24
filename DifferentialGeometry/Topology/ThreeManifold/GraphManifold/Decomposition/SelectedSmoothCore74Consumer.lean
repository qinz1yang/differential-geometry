import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1WSideBallGerm
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereZero
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

attribute [local instance] GraphManifold.ballCharts GraphManifold.ballSmooth ballConnected

def sphereOuterSolid74 : SolidParam74.{0, 0} (range (cycleBallPiece true).map) where
  Piece := ClosedCell 3
  param := (cycleBallPiece true).map
  embedding :=
    DifferentialGeometry.Topology.isSmoothEmbedding_comp_partialDiffeomorph (cycleBallAmbient true)
      isSmoothEmbedding_cellVal (by rw [cycleBallAmbient_source]; exact subset_univ _)
  range_eq := rfl

def sphereOuterCore74 : SelectedSmoothCore74.{0, 0} (range (cycleBallPiece true).map) :=
  .ball sphereOuterSolid74 (Diffeomorph.refl (𝓡∂ 3) (ClosedCell 3) ∞)

def sphereId74 : sphereW.Carrier ≃ₘ⟮𝓡 3, sphereW.model⟯ sphereW.Carrier :=
  Diffeomorph.refl sphereW.model sphereW.Carrier ∞

def sphereOuterPiece74 : PieceEmbedding sphereW :=
  sphereOuterCore74.piece (Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) sphereId74

theorem sphereOuterPiece74_map : sphereOuterPiece74.map = (cycleBallPiece true).map :=
  rfl

def sphereOuterModel74 : ZeroModel sphereOuterPiece74 :=
  .ball (Diffeomorph.refl (𝓡∂ 3) (ClosedCell 3) ∞)

theorem sphereOuterCore74_model :
    sphereOuterCore74.model (Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) sphereId74 =
      .inl sphereOuterModel74 :=
  rfl

theorem sphereOuterPiece74_boundary :
    pieceBoundary sphereOuterPiece74 = {x | 3 / 5 - sphereHeight x = 0} := by
  rw [← pieceBoundary_outerBall]
  refine (sphereOuterSolid74.pieceBoundary_toPiece
    (Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) sphereId74).trans ?_
  exact ((Set.image_image _ _ _).trans (Set.image_id' _)).trans
    sphereOuterSolid74.boundary_eq.symm

theorem sphereOuter_piece_of_core74 :
    ∃ P : PieceEmbedding sphereW, range P.map = range (cycleBallPiece true).map ∧
      pieceBoundary P = {x | 3 / 5 - sphereHeight x = 0} ∧
      ∃ iso : sphereOuterCore74.solid.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ P.Piece,
        (∀ q, P.map (iso q) = (cycleBallPiece true).map q) ∧
        ∃ m : ZeroModel P ⊕ {C : ClosedZeroPiece sphereW // C.piece = P},
          m.isRight = true ↔ sphereOuterCore74.IsClosed := by
  obtain ⟨P, h1, h2, iso, h3, m, h4⟩ := piece_of_selected_core_isotopy74 sphereOuterCore74
    (Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) sphereId74
    (Z := range (cycleBallPiece true).map) (Set.image_id _)
  refine ⟨P, h1.trans (Set.image_id _), ?_, iso, h3, m, h4⟩
  rw [h2, ← pieceBoundary_outerBall]
  exact (Set.image_id' _).trans sphereOuterSolid74.boundary_eq.symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
