module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PrimitiveFillingPieceMaps
public import DifferentialGeometry.Analysis.Real.FiniteMin

public section

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PrimitiveFillingPresentation



variable {W W' : CompactCarrier.{u}} {n r : ℕ}
  (B : PrimitiveFillingPresentation W n r) (B' : PrimitiveFillingPresentation W' n r)
  (g : (i : Option (Fin n)) →
    B.presentation.components.piece (B.piece i) ≃ₘ⟮B.presentation.cutCarrier.model,
      B'.presentation.cutCarrier.model⟯
        B'.presentation.components.piece (B'.piece i))
  (ψ : Fin r ⊕ Fin n → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)) (δ : ℝ)

theorem cutDiffeomorph_host_germ
    (hgerm : ∀ a p, p ∈ halfCollarSource → p.2.val 0 < δ →
      g none (B.presentation.pieceCollar (B.piece none) (B.product.port (B.port a)) p) =
        B'.presentation.pieceCollar (B'.piece none) (B'.product.port (B'.port a))
          (ψ a p.1, p.2))
    (a : Fin r ⊕ Fin n) (p : Torus × EuclideanHalfSpace 1)
    (hp : p ∈ halfCollarSource) (hlt : p.2.val 0 < δ) :
    B.cutDiffeomorph B' g
      (B.presentation.sideCollar (B.product.port (B.port a)).val p) =
        B'.presentation.sideCollar (B'.product.port (B'.port a)).val (ψ a p.1, p.2) := by
  have h := B.cutDiffeomorph_piece B' g none
    (B.presentation.pieceCollar (B.piece none) (B.product.port (B.port a)) p)
  rw [hgerm a p hp hlt] at h
  rw [B.presentation.pieceCollar_apply (B.piece none) (B.product.port (B.port a)) hp,
    B'.presentation.pieceCollar_apply (B'.piece none) (B'.product.port (B'.port a))
      (show (ψ a p.1, p.2) ∈ halfCollarSource from hp)] at h
  exact h

theorem cutDiffeomorph_solid_germ
    (hgerm : ∀ m p, p ∈ halfCollarSource → p.2.val 0 < δ →
      g (some m) (B.presentation.pieceCollar (B.piece (some m)) ((B.solid m).port 0) p) =
        B'.presentation.pieceCollar (B'.piece (some m)) ((B'.solid m).port 0)
          (DehnFilling.primitiveFillingCorrection (B.presentation.pairing.matching (B.seam m))
            (B'.presentation.pairing.matching (B'.seam m)) (ψ (.inr m)) p.1, p.2))
    (m : Fin n) (p : Torus × EuclideanHalfSpace 1)
    (hp : p ∈ halfCollarSource) (hlt : p.2.val 0 < δ) :
    B.cutDiffeomorph B' g (B.presentation.pairing.leftCollar (B.seam m) p) =
      B'.presentation.pairing.leftCollar (B'.seam m)
        (DehnFilling.primitiveFillingCorrection (B.presentation.pairing.matching (B.seam m))
          (B'.presentation.pairing.matching (B'.seam m)) (ψ (.inr m)) p.1, p.2) := by
  let f := DehnFilling.primitiveFillingCorrection (B.presentation.pairing.matching (B.seam m))
    (B'.presentation.pairing.matching (B'.seam m)) (ψ (.inr m))
  have h := B.cutDiffeomorph_piece B' g (some m)
    (B.presentation.pieceCollar (B.piece (some m)) ((B.solid m).port 0) p)
  rw [hgerm m p hp hlt] at h
  rw [B.presentation.pieceCollar_apply (B.piece (some m)) ((B.solid m).port 0) hp,
    B'.presentation.pieceCollar_apply (B'.piece (some m)) ((B'.solid m).port 0)
      (show (f p.1, p.2) ∈ halfCollarSource from hp), B.solid_port, B'.solid_port] at h
  exact h



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PrimitiveFillingPresentation
