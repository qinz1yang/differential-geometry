module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1Cycle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionTorusApplications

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

theorem nonempty_rawGraphPresentation_of_badVertexCount_eq_zero [Nonempty W.Carrier]
    (hsph : D.sphereSeamCount = 0) (hbad : D.badVertexCount = 0)
    (hnz : ∀ k C, D.vertex k ≠ .closedZero C)
    (hslim : ¬ ∃ (k : Fin D.vertexCount) (P : PieceEmbedding W) (p : P.Piece → Circle)
      (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p) (hsub : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) p q))
      (fib : SlimFibre P p) (hcl : (𝓡∂ 3).boundary P.Piece = ∅),
      D.vertex k = .slim P (.overCircle p hp hsub fib hcl))
    (hprodD : D.RimProduct) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) :=
  D.nonempty_rawGraphPresentation_of_badVertexCount_eq_zero_of_ballHandleCycle hsph hbad hnz hslim hprodD
    exists_solidTorus_of_ballHandleCycle_of_rimProduct

theorem nonempty_rawGraphPresentation_of_sphereMeasure_eq_zero [Nonempty W.Carrier]
    (hμ : D.sphereMeasure = 0)
    (hnz : ∀ k C, D.vertex k ≠ .closedZero C)
    (hslim : ¬ ∃ (k : Fin D.vertexCount) (P : PieceEmbedding W) (p : P.Piece → Circle)
      (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p) (hsub : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) p q))
      (fib : SlimFibre P p) (hcl : (𝓡∂ 3).boundary P.Piece = ∅),
      D.vertex k = .slim P (.overCircle p hp hsub fib hcl))
    (hprodD : D.RimProduct) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) :=
  D.nonempty_rawGraphPresentation_of_sphereMeasure_eq_zero_of_ballHandleCycle hμ hnz hslim hprodD
    exists_solidTorus_of_ballHandleCycle_of_rimProduct

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
