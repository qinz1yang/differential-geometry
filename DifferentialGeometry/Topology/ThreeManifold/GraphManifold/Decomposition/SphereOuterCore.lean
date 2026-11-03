module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BallNeckGerm
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereZero
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

attribute [local instance] GraphManifold.ballCharts GraphManifold.ballSmooth ballConnected

def sphereOuterSolid : SolidModel.{0, 0} (range (cycleBallPiece true).map) where
  Piece := ClosedCell 3
  param := (cycleBallPiece true).map
  embedding :=
    DifferentialGeometry.Topology.isSmoothEmbedding_comp_partialDiffeomorph (cycleBallAmbient true)
      isSmoothEmbedding_cellVal (by rw [cycleBallAmbient_source]; exact subset_univ _)
  range_eq := rfl

def sphereOuterCore : SelectedSmoothCore.{0, 0} (range (cycleBallPiece true).map) :=
  .ball sphereOuterSolid (Diffeomorph.refl (𝓡∂ 3) (ClosedCell 3) ∞)

def sphereId : sphereW.Carrier ≃ₘ⟮𝓡 3, sphereW.model⟯ sphereW.Carrier :=
  Diffeomorph.refl sphereW.model sphereW.Carrier ∞

def sphereOuterPiece : PieceEmbedding sphereW :=
  sphereOuterCore.piece (Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) sphereId

theorem sphereOuterPiece_map : sphereOuterPiece.map = (cycleBallPiece true).map :=
  rfl

def sphereOuterModel : ZeroModel sphereOuterPiece :=
  .ball (Diffeomorph.refl (𝓡∂ 3) (ClosedCell 3) ∞)

theorem sphereOuterCore_model :
    sphereOuterCore.model (Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) sphereId =
      .inl sphereOuterModel :=
  rfl

theorem sphereOuterPiece_boundary :
    pieceBoundary sphereOuterPiece = {x | 3 / 5 - sphereHeight x = 0} := by
  rw [← pieceBoundary_outerBall]
  refine (sphereOuterSolid.pieceBoundary_toPiece
    (Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) sphereId).trans ?_
  exact ((Set.image_image _ _ _).trans (Set.image_id' _)).trans
    sphereOuterSolid.boundary_eq.symm

theorem sphereOuter_piece_of_core :
    ∃ P : PieceEmbedding sphereW, range P.map = range (cycleBallPiece true).map ∧
      pieceBoundary P = {x | 3 / 5 - sphereHeight x = 0} ∧
      ∃ iso : sphereOuterCore.solid.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ P.Piece,
        (∀ q, P.map (iso q) = (cycleBallPiece true).map q) ∧
        ∃ m : ZeroModel P ⊕ {C : ClosedZeroPiece sphereW // C.piece = P},
          m.isRight = true ↔ sphereOuterCore.IsClosed := by
  obtain ⟨P, h1, h2, iso, h3, m, h4⟩ := piece_of_selected_core_isotopy74 sphereOuterCore
    (Diffeomorph.refl (𝓡 3) sphereW.Carrier ∞) sphereId
    (Z := range (cycleBallPiece true).map) (Set.image_id _)
  refine ⟨P, h1.trans (Set.image_id _), ?_, iso, h3, m, h4⟩
  rw [h2, ← pieceBoundary_outerBall]
  exact (Set.image_id' _).trans sphereOuterSolid.boundary_eq.symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
