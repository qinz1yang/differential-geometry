module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ClosedPieces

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

theorem boundary_eq_empty_and_exists_nonneg_of_closedZero [ConnectedSpace W.Carrier]
    (h : ∃ (k : Fin D.vertexCount) (C : ClosedZeroPiece W), D.vertex k = .closedZero C) :
    W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
      DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g' 0 := by
  obtain ⟨-, C, -⟩ := h
  exact C.boundary_eq_empty_and_exists_nonneg

theorem nonempty_rawGraphPresentation_of_slimCircle [ConnectedSpace W.Carrier]
    (h : ∃ (k : Fin D.vertexCount) (P : PieceEmbedding W) (p : P.Piece → Circle)
      (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p) (hsub : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) p q))
      (fib : SlimFibre P p) (hcl : (𝓡∂ 3).boundary P.Piece = ∅),
      D.vertex k = .slim P (.overCircle p hp hsub fib hcl)) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) := by
  obtain ⟨-, P, p, hp, hsub, fib, hcl, -⟩ := h
  exact exists_rawGraphPresentation_of_slimCircle P p hp hsub fib hcl

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
