module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCapProjective
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ProjectiveLens

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem SphereCutCapped.exists_capUnion_closedDiffeomorph {W : CompactCarrier.{u}}
    {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (X : SphereCutCapped W S E)
    (P : PieceEmbedding W) (j : Fin 2)
    (hside : ∀ q p, p ∈ S.collar.source → P.map q = S.collar p → 0 ≤ GraphManifold.sideSign j * p.2)
    {Y : ConnectedClosedOrientedManifold.{u} 3}
    (c : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      Y.Carrier ∞)
    (hc : Metric.closedBall 0 2 ⊆ c.source)
    {f : P.Piece → Y.Carrier} (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
    (hrange : range f = {x | x ∉ c '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1})
    (hbd : P.map '' (𝓡∂ 3).boundary P.Piece = S.zeroSphere)
    (hhalf : ∀ z s, 0 ≤ s → s < 1 → S.collar (z, GraphManifold.sideSign j * s) ∈ range P.map) :
    ∃ U : TopologicalSpace.Opens X.Q.Carrier,
      (U : Set X.Q.Carrier) = range (X.liftPiece P j hside).map ∪
        range (X.capping.cap (Fin.cast X.h2.symm j)) ∧
      IsCompact (U : Set X.Q.Carrier) ∧ Nonempty (U ≃ₘ⟮X.Q.model, 𝓡 3⟯ Y.Carrier) :=
  ⟨_, rfl, X.isCompact_capUnion P j hside,
    X.nonempty_capUnion_closedDiffeomorph P j hside c hc hf hrange hbd hhalf⟩

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)

theorem componentCarrier_projective_of_sphereSide (c : Fin D.sphereSeamCount)
    (X : SphereCutCapped W (D.sphereSeam c) E) (b : Bool)
    (h : ∃ (P : PieceEmbedding W)
      (c' : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier)
      (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
      (hrange : range f = {x | x ∉ c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}),
      D.vertex (D.sphereSide c b) = .zero P (.puncturedRP3 c' f hf hrange))
    (DQ : X.Q.Components) :
    Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ
        (X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b)))).Carrier ≃ₘ⟮
      (DifferentialGeometry.Topology.componentCarrier X.Q DQ
        (X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b)))).model, 𝓡 3⟯
      projectiveThreeSpaceLift.{u}.Carrier) := by
  obtain ⟨P, c', f, hf, hrange, hv⟩ := h
  exact D.componentCarrier_projective_of_puncturedProjectiveThreeSpace c X b hv DQ

theorem exists_rawGraphPresentation_component_of_puncturedProjectiveThreeSpace (c : Fin D.sphereSeamCount)
    (X : SphereCutCapped W (D.sphereSeam c) E) (b : Bool) {P : PieceEmbedding W}
    {c' : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold}
    {f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier} {hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f}
    {hrange : range f = {x | x ∉ c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}}
    (hv : D.vertex (D.sphereSide c b) = .zero P (.puncturedRP3 c' f hf hrange))
    (DQ : X.Q.Components) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ
        (X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b)))),
      G.components.count = 2 ∧ G.pairing.count = 1 ∧ G.externalCount = 0 := by
  obtain ⟨φ⟩ := D.componentCarrier_projective_of_puncturedProjectiveThreeSpace c X b hv DQ
  exact exists_rawGraphPresentation_of_projectiveThreeSpaceLift_diffeomorph φ

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
