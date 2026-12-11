module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormSplitSphereApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecStep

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

theorem exists_internalSphereCut_sphereInterval [ConnectedSpace W.Carrier]
    (hnz : ∀ k C, D.vertex k ≠ .closedZero C) (hσ : D.sphereSeamCount = 0)
    {k : Fin D.vertexCount} (hk : k ∈ D.badVertexSet) {P : PieceEmbedding W}
    {e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece}
    (hv : D.vertex k = .slim P (.sphereInterval e)) :
    ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
      Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
        (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
      ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i) (X.componentTori DQ i),
        D'.sphereSeamCount = 0 ∧ D'.badVertexCount < D.badVertexCount ∧
        (∀ k C, D'.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D'.RimProduct) := by
  obtain ⟨D'', c'', h1, hcount, hnz'', hrp⟩ := D.exists_splitSphereInterval hnz hσ hk hv
  obtain ⟨X, DQ, hX⟩ := D''.exists_sphereRecursionStep hnz'' c''
  refine ⟨D''.sphereSeam c'', X, DQ, fun i => ?_⟩
  rcases hX i with h | h | ⟨D', hσ', hb', hnz', hrp'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨D', by omega, by omega, hnz', fun hD => hrp' (hrp hD)⟩)

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
