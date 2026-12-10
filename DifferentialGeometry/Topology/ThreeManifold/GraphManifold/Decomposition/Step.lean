module

public import DifferentialGeometry.Geometry.Thurston.SphericalProductRawRecognition
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphericalSpaceFormGraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProduct
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormBadModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionApplications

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

theorem card_filter_badVertexSet_le (p : Fin D.vertexCount → Prop) [DecidablePred p] :
    (D.badVertexSet.filter p).card ≤ D.badVertexCount := by
  rw [← D.card_badVertexSet]
  exact Finset.card_filter_le _ _

theorem sphereMeasure_lt_of_sphereSeamCount_lt {W' : CompactCarrier.{u}} {n' : ℕ}
    {E' : Geometrization.GraphPresentation.BoundaryTori W' n'} (D' : DecompositionCertificate W' E')
    (p : Fin D.vertexCount → Prop) [DecidablePred p]
    (hσ : D'.sphereSeamCount < D.sphereSeamCount)
    (hb : D'.badVertexCount ≤ (D.badVertexSet.filter p).card) :
    D'.sphereMeasure < D.sphereMeasure := by
  have := D.card_filter_badVertexSet_le p
  unfold sphereMeasure
  omega

theorem sphereMeasure_lt_of_badVertexCount_lt {W' : CompactCarrier.{u}} {n' : ℕ}
    {E' : Geometrization.GraphPresentation.BoundaryTori W' n'} (D' : DecompositionCertificate W' E') (hσ : D.sphereSeamCount = 0)
    (hσ' : D'.sphereSeamCount = 0) (hb : D'.badVertexCount < D.badVertexCount) :
    D'.sphereMeasure < D.sphereMeasure := by
  unfold sphereMeasure
  omega

theorem exists_sphereStep_of_steps (hμ : 0 < D.sphereMeasure)
    (hS5 : ∀ c : Fin D.sphereSeamCount,
      ∃ (X : SphereCutCapped W (D.sphereSeam c) E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
        Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
        ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
            (X.componentTori DQ i),
          D'.sphereSeamCount < D.sphereSeamCount ∧
          D'.badVertexCount ≤ (D.badVertexSet.filter fun k => ∀ b, k ≠ D.sphereSide c b).card ∧
          (∀ k C, D'.vertex k ≠ .closedZero C) ∧
          (D.RimProduct → D'.RimProduct))
    (hN2 : D.sphereSeamCount = 0 → ∀ {k : Fin D.vertexCount}, k ∈ D.badVertexSet →
      ∀ {P : PieceEmbedding W}
        {c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold}
        {f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier}
        {hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f}
        {hr : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}},
      D.vertex k = .zero P (.puncturedRP3 c f hf hr) →
      ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
        Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
        ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
            (X.componentTori DQ i),
          D'.sphereSeamCount = 0 ∧ D'.badVertexCount < D.badVertexCount ∧
          (∀ k C, D'.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D'.RimProduct))
    (hN3 : D.sphereSeamCount = 0 → ∀ {k : Fin D.vertexCount}, k ∈ D.badVertexSet →
      ∀ {P : PieceEmbedding W}
        {e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece},
      D.vertex k = .slim P (.sphereInterval e) →
      ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
        Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
        ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
            (X.componentTori DQ i),
          D'.sphereSeamCount = 0 ∧ D'.badVertexCount < D.badVertexCount ∧
          (∀ k C, D'.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D'.RimProduct)) :
    ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
      Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
        (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
      ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i) (X.componentTori DQ i),
        D'.sphereMeasure < D.sphereMeasure ∧ (∀ k C, D'.vertex k ≠ .closedZero C) ∧
        (D.RimProduct → D'.RimProduct) := by
  by_cases hσ : 0 < D.sphereSeamCount
  · obtain ⟨X, DQ, hX⟩ := hS5 ⟨0, hσ⟩
    refine ⟨_, X, DQ, fun i => ?_⟩
    rcases hX i with h | h | ⟨D', hs, hb, hz, hp⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨D', D.sphereMeasure_lt_of_sphereSeamCount_lt D' _ hs hb, hz, hp⟩)
  · have hσ0 : D.sphereSeamCount = 0 := by omega
    obtain ⟨k, hk, ⟨P, c, f, hf, hr, hv⟩ | ⟨P, e, hv⟩⟩ :=
      D.exists_bad_model_of_sphereMeasure_pos hσ0 hμ
    · obtain ⟨S, X, DQ, hX⟩ := hN2 hσ0 hk hv
      refine ⟨S, X, DQ, fun i => ?_⟩
      rcases hX i with h | h | ⟨D', hs, hb, hz, hp⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨D', D.sphereMeasure_lt_of_badVertexCount_lt D' hσ0 hs hb, hz, hp⟩)
    · obtain ⟨S, X, DQ, hX⟩ := hN3 hσ0 hk hv
      refine ⟨S, X, DQ, fun i => ?_⟩
      rcases hX i with h | h | ⟨D', hs, hb, hz, hp⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨D', D.sphereMeasure_lt_of_badVertexCount_lt D' hσ0 hs hb, hz, hp⟩)

end DecompositionCertificate

theorem nonempty_rawGraphPresentation_of_projectiveDiffeomorph (X : CompactCarrier.{u})
    (e : X.Carrier ≃ₘ⟮X.model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation X) := by
  obtain ⟨G⟩ := DifferentialGeometry.Topology.ThreeManifold.Geometrization.nonempty_rawGraphPresentation_projectiveThreeSpaceLift.{u}
  exact Geometrization.nonempty_rawGraphPresentation_of_carrierDiffeomorph G e.symm

theorem SphereCutCapped.nonempty_rawGraphPresentation_of_components {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    (X : SphereCutCapped W S E) (DQ : X.Q.Components)
    (hA3 : DQ.count = 1 → (∀ i, Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) →
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W))
    (hA4 : DQ.count = 2 → (∀ i, Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) →
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W))
    (h : ∀ i, Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i))) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) := by
  rcases X.components_count DQ with h1 | h2
  · exact hA3 h1 fun i => (h i).some
  · exact hA4 h2 fun i => (h i).some

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
