module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ComponentsApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormBadModelsApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCapBallApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCapProjective
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCert

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem sphereSide_model (c : Fin D.sphereSeamCount) (b : Bool) :
    (D.vertex (D.sphereSide c b)).IsBall ∨
    (∃ (P : PieceEmbedding W)
      (c' : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier)
      (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
      (hrange : range f = {x | x ∉ c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}),
      D.vertex (D.sphereSide c b) = .zero P (.puncturedRP3 c' f hf hrange)) ∨
    (∃ (P : PieceEmbedding W)
      (e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece),
      D.vertex (D.sphereSide c b) = .slim P (.sphereInterval e)) :=
  D.sphereSide_cases c b

theorem exists_sphereRecursionStep [ConnectedSpace W.Carrier]
    (hnz : ∀ k C, D.vertex k ≠ .closedZero C) (c : Fin D.sphereSeamCount) :
    ∃ (X : SphereCutCapped W (D.sphereSeam c) E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
      Nonempty (RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
      Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
        (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
      ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i) (X.componentTori DQ i),
        D'.sphereSeamCount < D.sphereSeamCount ∧
        D'.badVertexCount ≤ (D.badVertexSet.filter fun k => ∀ b, k ≠ D.sphereSide c b).card ∧
        (∀ k C, D'.vertex k ≠ .closedZero C) ∧
        (D.RimProduct → D'.RimProduct) := by
  obtain ⟨X⟩ := exists_sphereCutCapped W (D.sphereSeam c) E D.external_exhausted
    fun i => D.external_sphereSeam_disjoint i c
  obtain ⟨DQ⟩ := X.nonempty_components
  refine ⟨X, DQ, fun i => ?_⟩
  by_cases hball : ∃ b, X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b)) = i ∧
      (D.vertex (D.sphereSide c b)).IsBall
  · obtain ⟨b, hb, hk⟩ := hball
    subst hb
    exact Or.inl (D.nonempty_rawGraphPresentation_component_of_ball c X b hk DQ)
  by_cases hrp : ∃ b, X.spherePiece DQ (Fin.cast X.h2.symm (sideCopy b)) = i ∧
      ∃ (P : PieceEmbedding W)
        (c' : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
        (f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier)
        (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
        (hrange : range f = {x | x ∉ c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}),
        D.vertex (D.sphereSide c b) = .zero P (.puncturedRP3 c' f hf hrange)
  · obtain ⟨b, hb, P, c', f, hf, hr, hv⟩ := hrp
    subst hb
    exact Or.inr (Or.inl (D.componentCarrier_projective_of_puncturedProjectiveThreeSpace c X b hv DQ))
  · refine Or.inr (Or.inr (D.exists_cappedComponentCertificate hnz c X DQ i fun b hb => ?_))
    rcases D.sphereSide_model c b with h | h | h
    · exact (hball ⟨b, hb, h⟩).elim
    · exact (hrp ⟨b, hb, h⟩).elim
    · exact h

theorem exists_sphereRecursionStep_sphereMeasure_lt [ConnectedSpace W.Carrier]
    (hnz : ∀ k C, D.vertex k ≠ .closedZero C) (c : Fin D.sphereSeamCount) :
    ∃ (X : SphereCutCapped W (D.sphereSeam c) E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
      Nonempty (RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
      Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
        (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
      ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i) (X.componentTori DQ i),
        D'.sphereMeasure < D.sphereMeasure ∧ (∀ k C, D'.vertex k ≠ .closedZero C) ∧
        (D.RimProduct → D'.RimProduct) := by
  obtain ⟨X, DQ, h⟩ := D.exists_sphereRecursionStep hnz c
  refine ⟨X, DQ, fun i => ?_⟩
  rcases h i with h | h | ⟨D', hs, hb, hz, hr⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨D', ?_, hz, hr⟩)
    have hle : (D.badVertexSet.filter fun k => ∀ b, k ≠ D.sphereSide c b).card ≤
        D.badVertexCount := by
      rw [← D.card_badVertexSet]
      exact Finset.card_filter_le _ _
    unfold sphereMeasure
    omega

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
