module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormSphereCutInterval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormSplitProjective

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)

theorem exists_internalSphereCut_puncturedRP3 [ConnectedSpace W.Carrier]
    (hnz : ∀ k C, D.vertex k ≠ .closedZero C) (hσ : D.sphereSeamCount = 0)
    {k : Fin D.vertexCount} (hk : k ∈ D.badVertexSet) {P : PieceEmbedding W}
    {c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold}
    {f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier} {hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f}
    {hr : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}}
    (hv : D.vertex k = .zero P (.puncturedRP3 c f hf hr)) :
    ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
      Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
        (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
      ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
          (X.componentTori DQ i),
        D'.sphereSeamCount = 0 ∧ D'.badVertexCount < D.badVertexCount ∧
        (∀ k C, D'.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D'.RimProduct) := by
  obtain ⟨D'', c'', h1, hcount, hnz'', hrp⟩ := D.exists_splitPuncturedRP3 hnz hσ hk hv
  obtain ⟨X, DQ, hX⟩ := D''.exists_sphereRecursionStep hnz'' c''
  refine ⟨D''.sphereSeam c'', X, DQ, fun i => ?_⟩
  rcases hX i with h | h | ⟨D', hσ', hb', hnz', hrp'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨D', by omega, by omega, hnz', fun hD => hrp' (hrp hD)⟩)

theorem exists_internalSphereCut_of_sphereSeamCount_eq_zero [ConnectedSpace W.Carrier]
    (hnz : ∀ k C, D.vertex k ≠ .closedZero C) (hσ : D.sphereSeamCount = 0)
    (hμ : 0 < D.sphereMeasure) :
    ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
      Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
        (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
      ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
          (X.componentTori DQ i),
        D'.sphereSeamCount = 0 ∧ D'.badVertexCount < D.badVertexCount ∧
        (∀ k C, D'.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D'.RimProduct) := by
  obtain ⟨k, hk, ⟨P, c, f, hf, hr, hv⟩ | ⟨P, e, hv⟩⟩ :=
    D.exists_bad_model_of_sphereMeasure_pos hσ hμ
  · exact D.exists_internalSphereCut_puncturedRP3 hnz hσ hk hv
  · exact D.exists_internalSphereCut_sphereInterval hnz hσ hk hv

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
