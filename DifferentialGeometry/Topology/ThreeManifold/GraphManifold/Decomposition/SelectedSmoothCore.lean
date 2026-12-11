module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport
public import DifferentialGeometry.Geometry.Boundary.EmbeddingFrontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Boundary
open Manifold
open scoped Manifold ContDiff Topology

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] ballCharts ballSmooth

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure SolidModel {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X]
    (A : Set X) where
  Piece : Type u
  [topology : TopologicalSpace Piece]
  [charts : ChartedSpace (EuclideanHalfSpace 3) Piece]
  [manifold : IsManifold (𝓡∂ 3) ∞ Piece]
  [compact : CompactSpace Piece]
  [hausdorff : T2Space Piece]
  [secondCountable : SecondCountableTopology Piece]
  [connected : ConnectedSpace Piece]
  param : Piece → X
  embedding : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ param
  range_eq : range param = A

attribute [instance] SolidModel.topology SolidModel.charts SolidModel.manifold
  SolidModel.compact SolidModel.hausdorff SolidModel.secondCountable
  SolidModel.connected

inductive SelectedSmoothCore {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X]
    [IsManifold (𝓡 3) ∞ X] (A : Set X) : Type (max (u + 1) v)
  | ball (S : SolidModel.{u, v} A) (e : S.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
  | solidTorus (S : SolidModel.{u, v} A)
      (e : solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯ S.Piece)
  | twistedIBundle (S : SolidModel.{u, v} A)
      (e : mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model, 𝓡∂ 3⟯ S.Piece)
  | puncturedRP3 (S : SolidModel.{u, v} A)
      (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : S.Piece → projectiveThreeSpaceLift.{u}.Carrier)
      (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
      (hrange : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1})
  | closed (S : SolidModel.{u, v} A) (Q : ConnectedClosedOrientedManifold.{u} 3)
      (metric : SmoothRiemannianMetric (𝓡 3) Q.Carrier)
      (nonneg : DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow metric 0)
      (ident : S.Piece ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Q.Carrier)
      (boundary_empty : (𝓡∂ 3).boundary S.Piece = ∅)

variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {A : Set X}

namespace SolidModel

omit [IsManifold (𝓡 3) ∞ X] in
theorem mfderiv_bijective (S : SolidModel.{u, v} A) (q : S.Piece) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3) S.param q) :=
  DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) (𝓡 3)
    S.param q (S.embedding.isImmersion.isImmersionAt q) (by simp)

def toPiece {W : CompactCarrier.{u}} (S : SolidModel.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) : PieceEmbedding W :=
  PieceEmbedding.ofComp S.Piece S.param S.embedding.contMDiff S.mfderiv_bijective
    S.embedding.isEmbedding.injective (Ψ.trans e)

omit [IsManifold (𝓡 3) ∞ X] in
theorem toPiece_map {W : CompactCarrier.{u}} (S : SolidModel.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (q : S.Piece) :
    (S.toPiece Ψ e).map q = e (Ψ (S.param q)) :=
  rfl

omit [IsManifold (𝓡 3) ∞ X] in
theorem range_toPiece {W : CompactCarrier.{u}} (S : SolidModel.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    range (S.toPiece Ψ e).map = e '' (Ψ '' A) := by
  refine (PieceEmbedding.ofComp_range S.Piece S.param S.embedding.contMDiff
    S.mfderiv_bijective S.embedding.isEmbedding.injective (Ψ.trans e)).1.trans ?_
  rw [S.range_eq, Set.image_image]
  rfl

end SolidModel

section Boundary

variable [T2Space X]

namespace SolidModel

theorem boundary_eq (S : SolidModel.{u, v} A) :
    S.param '' (𝓡∂ 3).boundary S.Piece = frontier A := by
  have h := image_boundary_eq_frontier_of_fullRank_closedEmbedding S.param
    S.embedding.contMDiff
    (S.embedding.contMDiff.continuous.isClosedEmbedding S.embedding.isEmbedding.injective)
    (fun q => (S.mfderiv_bijective q).1) (by simp)
  rwa [S.range_eq] at h

theorem pieceBoundary_toPiece {W : CompactCarrier.{u}} (S : SolidModel.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    Decomposition.pieceBoundary (S.toPiece Ψ e) = e '' (Ψ '' frontier A) := by
  refine (PieceEmbedding.ofComp_range S.Piece S.param S.embedding.contMDiff
    S.mfderiv_bijective S.embedding.isEmbedding.injective (Ψ.trans e)).2.trans ?_
  rw [S.boundary_eq, Set.image_image]
  rfl

theorem pieceBoundary_toPiece_frontier {W : CompactCarrier.{u}} (S : SolidModel.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    Decomposition.pieceBoundary (S.toPiece Ψ e) = e '' frontier (Ψ '' A) := by
  have hHomeo : IsHomeomorph (Ψ : X → X) :=
    ⟨Ψ.continuous, Ψ.toHomeomorph.isOpenMap, EquivLike.bijective Ψ⟩
  rw [S.pieceBoundary_toPiece,
    IsHomeomorph.image_frontier (f := (Ψ : X → X)) hHomeo A]

end SolidModel

end Boundary

namespace SelectedSmoothCore

def solid : SelectedSmoothCore.{u, v} A → SolidModel.{u, v} A
  | .ball S _ => S
  | .solidTorus S _ => S
  | .twistedIBundle S _ => S
  | .puncturedRP3 S _ _ _ _ => S
  | .closed S _ _ _ _ _ => S

protected def IsClosed : SelectedSmoothCore.{u, v} A → Prop
  | .closed .. => True
  | _ => False

def piece {W : CompactCarrier.{u}} (Q : SelectedSmoothCore.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) : PieceEmbedding W :=
  Q.solid.toPiece Ψ e

def model {W : CompactCarrier.{u}} (Q : SelectedSmoothCore.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    ZeroModel (Q.piece Ψ e) ⊕ {C : ClosedZeroPiece W // C.piece = Q.piece Ψ e} :=
  match Q with
  | .ball _ eb => .inl (.ball eb)
  | .solidTorus _ es => .inl (.solidTorus es)
  | .twistedIBundle _ em => .inl (.twistedIBundle em)
  | .puncturedRP3 _ c f hf hr => .inl (.puncturedRP3 c f hf hr)
  | .closed S Qm metric nonneg ident be =>
      .inr ⟨⟨S.toPiece Ψ e, be, Qm, metric, nonneg, ident⟩, rfl⟩

theorem model_isRight_iff {W : CompactCarrier.{u}} {Q : SelectedSmoothCore.{u, v} A}
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    (Q.model Ψ e).isRight = true ↔ Q.IsClosed := by
  cases Q <;> simp [model, SelectedSmoothCore.IsClosed]

theorem model_closed {W : CompactCarrier.{u}} (S : SolidModel.{u, v} A)
    (Qm : ConnectedClosedOrientedManifold.{u} 3) (metric : SmoothRiemannianMetric (𝓡 3) Qm.Carrier)
    (nonneg : DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow metric 0)
    (ident : S.Piece ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Qm.Carrier) (be : (𝓡∂ 3).boundary S.Piece = ∅)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    (SelectedSmoothCore.closed S Qm metric nonneg ident be).model Ψ e =
      .inr ⟨⟨S.toPiece Ψ e, be, Qm, metric, nonneg, ident⟩, rfl⟩ :=
  rfl

theorem piece_map {W : CompactCarrier.{u}} (Q : SelectedSmoothCore.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (q : Q.solid.Piece) :
    (Q.piece Ψ e).map q = e (Ψ (Q.solid.param q)) :=
  rfl

end SelectedSmoothCore

section Z1

variable [T2Space X]

theorem piece_of_selected_core_isotopy {W : CompactCarrier.{u}}
    (Q : SelectedSmoothCore.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) {Z : Set X} (hZ : Ψ '' A = Z) :
    ∃ P : PieceEmbedding W, range P.map = e '' Z ∧ Decomposition.pieceBoundary P = e '' frontier Z ∧
      ∃ iso : Q.solid.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ P.Piece,
        (∀ q, P.map (iso q) = e (Ψ (Q.solid.param q))) ∧
        ∃ m : ZeroModel P ⊕ {C : ClosedZeroPiece W // C.piece = P},
          m.isRight = true ↔ Q.IsClosed := by
  subst hZ
  exact ⟨Q.piece Ψ e, Q.solid.range_toPiece Ψ e, Q.solid.pieceBoundary_toPiece_frontier Ψ e,
    Diffeomorph.refl (𝓡∂ 3) Q.solid.Piece ∞, fun _ => rfl, Q.model Ψ e,
    SelectedSmoothCore.model_isRight_iff Ψ e⟩

end Z1

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
