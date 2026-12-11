module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormBadModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormSplitSphere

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

theorem exists_splitSphereInterval (hnz : ∀ k C, D.vertex k ≠ .closedZero C)
    (hσ : D.sphereSeamCount = 0) {k : Fin D.vertexCount} (hk : k ∈ D.badVertexSet)
    {P : PieceEmbedding W}
    {e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece}
    (hv : D.vertex k = .slim P (.sphereInterval e)) :
    ∃ (D'' : DecompositionCertificate W E) (c'' : Fin D''.sphereSeamCount),
      D''.sphereSeamCount = 1 ∧
      (D''.badVertexSet.filter fun k => ∀ b, k ≠ D''.sphereSide c'' b).card + 1 ≤
        D.badVertexCount ∧
      (∀ k C, D''.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D''.RimProduct) := by
  have hK : P.middleZone e ⊆ interior (D.vertex k).image ∩ W.interior := by
    rw [image_eq_of_sphereInterval hv]
    exact P.middleZone_subset e
  obtain ⟨ε, hε, hε1, hdisj, -, -, hrp⟩ :=
    D.exists_shrinkRims_avoiding_interior (P.isCompact_middleZone e) hK
  have hσ' : (D.shrinkRims ε hε hε1).sphereSeamCount = 0 := hσ
  have hv' : (D.shrinkRims ε hε hε1).vertex k = .slim P (.sphereInterval e) := hv
  have hk' : k ∈ (D.shrinkRims ε hε hε1).badVertexSet := by
    rw [D.badVertexSet_shrinkRims ε hε hε1]
    exact hk
  have hnz' : ∀ j C, (D.shrinkRims ε hε hε1).vertex j ≠ .closedZero C := hnz
  refine ⟨(D.shrinkRims ε hε hε1).splitSphereInterval hσ' hv' hdisj, ⟨0, Nat.one_pos⟩, rfl,
    ?_, splitSphereInterval_ne_closedZero hσ' hv' hdisj hnz',
    fun hD => RimProduct.splitSphereInterval hσ' hv' hdisj (hrp hD)⟩
  exact (card_filter_badVertexSet_splitSphereInterval hσ' hv' hdisj hk').trans_eq
    (D.badVertexCount_shrinkRims ε hε hε1)

theorem exists_puncturedRP3_or_splitSphereInterval (hnz : ∀ k C, D.vertex k ≠ .closedZero C)
    (hσ : D.sphereSeamCount = 0) (hμ : 0 < D.sphereMeasure) :
    (∃ k ∈ D.badVertexSet, ∃ (P : PieceEmbedding W)
      (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier)
      (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
      (hr : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}),
      D.vertex k = .zero P (.puncturedRP3 c f hf hr)) ∨
    ∃ (D'' : DecompositionCertificate W E) (c'' : Fin D''.sphereSeamCount),
      D''.sphereSeamCount = 1 ∧
      (D''.badVertexSet.filter fun k => ∀ b, k ≠ D''.sphereSide c'' b).card + 1 ≤
        D.badVertexCount ∧
      (∀ k C, D''.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D''.RimProduct) := by
  obtain ⟨k, hk, h | ⟨P, e, hv⟩⟩ := D.exists_bad_model_of_sphereMeasure_pos hσ hμ
  · exact Or.inl ⟨k, hk, h⟩
  · exact Or.inr (D.exists_splitSphereInterval hnz hσ hk hv)

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
