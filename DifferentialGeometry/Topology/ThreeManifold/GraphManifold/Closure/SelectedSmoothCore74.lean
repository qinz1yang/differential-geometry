import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0Base
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39CarrierTransport74
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import DifferentialGeometry.Geometry.Boundary.EmbeddingFrontier

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Boundary
open Manifold
open scoped Manifold ContDiff Topology

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] ballCharts_ASMCERT ballSmooth_ASMCERT

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure SolidParam74 {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X]
    [IsManifold (𝓡 3) ∞ X] (A : Set X) where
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

attribute [instance] SolidParam74.topology SolidParam74.charts SolidParam74.manifold
  SolidParam74.compact SolidParam74.hausdorff SolidParam74.secondCountable
  SolidParam74.connected

inductive SelectedSmoothCore74 {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X]
    [IsManifold (𝓡 3) ∞ X] (A : Set X) : Type (max (u + 1) v)
  | ball (S : SolidParam74.{u, v} A) (e : S.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
  | solidTorus (S : SolidParam74.{u, v} A)
      (e : solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯ S.Piece)
  | twistedIBundle (S : SolidParam74.{u, v} A)
      (e : mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model, 𝓡∂ 3⟯ S.Piece)
  | puncturedRP3 (S : SolidParam74.{u, v} A)
      (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : S.Piece → projectiveThreeSpaceLift.{u}.Carrier)
      (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
      (hrange : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1})
  | closed (S : SolidParam74.{u, v} A) (Q : ConnectedClosedOrientedManifold.{u} 3)
      (metric : SmoothRiemannianMetric (𝓡 3) Q.Carrier)
      (nonneg : DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow metric 0)
      (ident : S.Piece ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Q.Carrier)
      (boundary_empty : (𝓡∂ 3).boundary S.Piece = ∅)

variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {A : Set X}

namespace SolidParam74

theorem mfderiv_bijective (S : SolidParam74.{u, v} A) (q : S.Piece) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3) S.param q) :=
  DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) (𝓡 3)
    S.param q (S.embedding.isImmersion.isImmersionAt q) (by simp)

def toPiece {W : CompactCarrier.{u}} (S : SolidParam74.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) : PieceEmbedding W :=
  PieceEmbedding.ofComp74 S.Piece S.param S.embedding.contMDiff S.mfderiv_bijective
    S.embedding.isEmbedding.injective (Ψ.trans e)

theorem toPiece_map {W : CompactCarrier.{u}} (S : SolidParam74.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (q : S.Piece) :
    (S.toPiece Ψ e).map q = e (Ψ (S.param q)) :=
  rfl

theorem range_toPiece {W : CompactCarrier.{u}} (S : SolidParam74.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    range (S.toPiece Ψ e).map = e '' (Ψ '' A) := by
  refine (PieceEmbedding.ofComp74_range S.Piece S.param S.embedding.contMDiff
    S.mfderiv_bijective S.embedding.isEmbedding.injective (Ψ.trans e)).1.trans ?_
  rw [S.range_eq, Set.image_image]
  rfl

end SolidParam74

section Boundary

variable [T2Space X]

namespace SolidParam74

theorem boundary_eq (S : SolidParam74.{u, v} A) :
    S.param '' (𝓡∂ 3).boundary S.Piece = frontier A := by
  have h := image_boundary_eq_frontier_of_fullRank_closedEmbedding S.param
    S.embedding.contMDiff
    (S.embedding.contMDiff.continuous.isClosedEmbedding S.embedding.isEmbedding.injective)
    (fun q => (S.mfderiv_bijective q).1) (by simp)
  rwa [S.range_eq] at h

theorem pieceBoundary_toPiece {W : CompactCarrier.{u}} (S : SolidParam74.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    FC39P0.pieceBoundary (S.toPiece Ψ e) = e '' (Ψ '' frontier A) := by
  refine (PieceEmbedding.ofComp74_range S.Piece S.param S.embedding.contMDiff
    S.mfderiv_bijective S.embedding.isEmbedding.injective (Ψ.trans e)).2.trans ?_
  rw [S.boundary_eq, Set.image_image]
  rfl

theorem pieceBoundary_toPiece_frontier {W : CompactCarrier.{u}} (S : SolidParam74.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    FC39P0.pieceBoundary (S.toPiece Ψ e) = e '' frontier (Ψ '' A) := by
  rw [S.pieceBoundary_toPiece, image_frontier_R74 Ψ A]

end SolidParam74

end Boundary

namespace SelectedSmoothCore74

def solid : SelectedSmoothCore74.{u, v} A → SolidParam74.{u, v} A
  | .ball S _ => S
  | .solidTorus S _ => S
  | .twistedIBundle S _ => S
  | .puncturedRP3 S _ _ _ _ => S
  | .closed S _ _ _ _ _ => S

def IsClosed : SelectedSmoothCore74.{u, v} A → Prop
  | .closed .. => True
  | _ => False

def piece {W : CompactCarrier.{u}} (Q : SelectedSmoothCore74.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) : PieceEmbedding W :=
  Q.solid.toPiece Ψ e

def model {W : CompactCarrier.{u}} (Q : SelectedSmoothCore74.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    ZeroModel (Q.piece Ψ e) ⊕ {C : ClosedZeroPiece W // C.piece = Q.piece Ψ e} :=
  match Q with
  | .ball _ eb => .inl (.ball eb)
  | .solidTorus _ es => .inl (.solidTorus es)
  | .twistedIBundle _ em => .inl (.twistedIBundle em)
  | .puncturedRP3 _ c f hf hr => .inl (.puncturedRP3 c f hf hr)
  | .closed S Qm metric nonneg ident be =>
      .inr ⟨⟨S.toPiece Ψ e, be, Qm, metric, nonneg, ident⟩, rfl⟩

theorem model_isRight_iff {W : CompactCarrier.{u}} {Q : SelectedSmoothCore74.{u, v} A}
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    (Q.model Ψ e).isRight = true ↔ Q.IsClosed := by
  cases Q <;> simp [model, IsClosed]

theorem model_closed {W : CompactCarrier.{u}} (S : SolidParam74.{u, v} A)
    (Qm : ConnectedClosedOrientedManifold.{u} 3) (metric : SmoothRiemannianMetric (𝓡 3) Qm.Carrier)
    (nonneg : DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow metric 0)
    (ident : S.Piece ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Qm.Carrier) (be : (𝓡∂ 3).boundary S.Piece = ∅)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) :
    (SelectedSmoothCore74.closed S Qm metric nonneg ident be).model Ψ e =
      .inr ⟨⟨S.toPiece Ψ e, be, Qm, metric, nonneg, ident⟩, rfl⟩ :=
  rfl

theorem piece_map {W : CompactCarrier.{u}} (Q : SelectedSmoothCore74.{u, v} A)
    (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X) (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) (q : Q.solid.Piece) :
    (Q.piece Ψ e).map q = e (Ψ (Q.solid.param q)) :=
  rfl

end SelectedSmoothCore74

section Z1

variable [T2Space X]

theorem piece_of_selected_core_isotopy74 {W : CompactCarrier.{u}}
    (Q : SelectedSmoothCore74.{u, v} A) (Ψ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X)
    (e : X ≃ₘ⟮𝓡 3, W.model⟯ W.Carrier) {Z : Set X} (hZ : Ψ '' A = Z) :
    ∃ P : PieceEmbedding W, range P.map = e '' Z ∧ FC39P0.pieceBoundary P = e '' frontier Z ∧
      ∃ iso : Q.solid.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ P.Piece,
        (∀ q, P.map (iso q) = e (Ψ (Q.solid.param q))) ∧
        ∃ m : ZeroModel P ⊕ {C : ClosedZeroPiece W // C.piece = P},
          m.isRight = true ↔ Q.IsClosed := by
  subst hZ
  exact ⟨Q.piece Ψ e, Q.solid.range_toPiece Ψ e, Q.solid.pieceBoundary_toPiece_frontier Ψ e,
    Diffeomorph.refl (𝓡∂ 3) Q.solid.Piece ∞, fun _ => rfl, Q.model Ψ e,
    SelectedSmoothCore74.model_isRight_iff Ψ e⟩

end Z1

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
