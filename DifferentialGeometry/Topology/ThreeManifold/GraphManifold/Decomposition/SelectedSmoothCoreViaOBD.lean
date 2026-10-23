import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem image_frontier_of_isOpenEmbedding_OBD {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ι : X → Y} (hι : Topology.IsOpenEmbedding ι) {A : Set X}
    (hA : IsCompact A) : ι '' frontier A = frontier (ι '' A) := by
  have hpre : ι ⁻¹' frontier (ι '' A) = frontier A := by
    rw [hι.isOpenMap.preimage_frontier_eq_frontier_preimage hι.continuous,
      hι.injective.preimage_image]
  have hsub : frontier (ι '' A) ⊆ range ι := by
    have hcl : IsClosed (ι '' A) := (hA.image hι.continuous).isClosed
    exact (frontier_subset_closure.trans hcl.closure_subset).trans (image_subset_range ι A)
  rw [← hpre, image_preimage_eq_of_subset hsub]

variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {A : Set X} {W : CompactCarrier.{u}}

namespace SolidParam74

theorem mfderiv_comp_bijective_OBD (S : SolidParam74.{u, v} A) {ι : X → W.Carrier}
    (hι : ContMDiff (𝓡 3) W.model ∞ ι) (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x))
    (q : S.Piece) : Bijective (mfderiv (𝓡∂ 3) W.model (ι ∘ S.param) q) := by
  have h1 : MDifferentiableAt (𝓡∂ 3) (𝓡 3) S.param q :=
    (S.embedding.contMDiff q).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) W.model ι (S.param q) := (hι _).mdifferentiableAt (by simp)
  rw [mfderiv_comp q h2 h1]
  exact (hιb _).comp (S.mfderiv_bijective q)

def toPieceVia_OBD (S : SolidParam74.{u, v} A) (ι : X → W.Carrier)
    (hι : ContMDiff (𝓡 3) W.model ∞ ι) (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x))
    (hιi : Injective ι) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier) : PieceEmbedding W :=
  PieceEmbedding.ofComp74 S.Piece (ι ∘ S.param) (hι.comp S.embedding.contMDiff)
    (S.mfderiv_comp_bijective_OBD hι hιb) (hιi.comp S.embedding.isEmbedding.injective) Ψ

theorem toPieceVia_map_OBD (S : SolidParam74.{u, v} A) (ι : X → W.Carrier)
    (hι : ContMDiff (𝓡 3) W.model ∞ ι) (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x))
    (hιi : Injective ι) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier) (q : S.Piece) :
    (S.toPieceVia_OBD ι hι hιb hιi Ψ).map q = Ψ (ι (S.param q)) :=
  rfl

theorem range_toPieceVia_OBD (S : SolidParam74.{u, v} A) (ι : X → W.Carrier)
    (hι : ContMDiff (𝓡 3) W.model ∞ ι) (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x))
    (hιi : Injective ι) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier) :
    range (S.toPieceVia_OBD ι hι hιb hιi Ψ).map = Ψ '' (ι '' A) := by
  change range (Ψ ∘ ι ∘ S.param) = _
  rw [range_comp, range_comp, S.range_eq]

theorem pieceBoundary_toPieceVia_OBD [T2Space X] (S : SolidParam74.{u, v} A) (ι : X → W.Carrier)
    (hι : ContMDiff (𝓡 3) W.model ∞ ι) (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x))
    (hιi : Injective ι) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier) :
    FC39P0.pieceBoundary (S.toPieceVia_OBD ι hι hιb hιi Ψ) = Ψ '' (ι '' frontier A) := by
  change (Ψ ∘ ι ∘ S.param) '' (𝓡∂ 3).boundary S.Piece = _
  rw [image_comp, image_comp, S.boundary_eq]

theorem isCompact_OBD (S : SolidParam74.{u, v} A) : IsCompact A := by
  rw [← S.range_eq]
  exact isCompact_range S.embedding.contMDiff.continuous

end SolidParam74

namespace SelectedSmoothCore74

def pieceVia_OBD (Q : SelectedSmoothCore74.{u, v} A) (ι : X → W.Carrier)
    (hι : ContMDiff (𝓡 3) W.model ∞ ι) (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x))
    (hιi : Injective ι) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier) : PieceEmbedding W :=
  Q.solid.toPieceVia_OBD ι hι hιb hιi Ψ

def modelVia_OBD (Q : SelectedSmoothCore74.{u, v} A) (ι : X → W.Carrier)
    (hι : ContMDiff (𝓡 3) W.model ∞ ι) (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x))
    (hιi : Injective ι) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier) :
    ZeroModel (Q.pieceVia_OBD ι hι hιb hιi Ψ) ⊕
      {C : ClosedZeroPiece W // C.piece = Q.pieceVia_OBD ι hι hιb hιi Ψ} :=
  match Q with
  | .ball _ eb => .inl (.ball eb)
  | .solidTorus _ es => .inl (.solidTorus es)
  | .twistedIBundle _ em => .inl (.twistedIBundle em)
  | .puncturedRP3 _ c f hf hr => .inl (.puncturedRP3 c f hf hr)
  | .closed S Qm metric nonneg ident be =>
      .inr ⟨⟨S.toPieceVia_OBD ι hι hιb hιi Ψ, be, Qm, metric, nonneg, ident⟩, rfl⟩

theorem modelVia_isRight_iff_OBD {Q : SelectedSmoothCore74.{u, v} A} (ι : X → W.Carrier)
    (hι : ContMDiff (𝓡 3) W.model ∞ ι) (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x))
    (hιi : Injective ι) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier) :
    (Q.modelVia_OBD ι hι hιb hιi Ψ).isRight = true ↔ Q.IsClosed := by
  cases Q <;> simp [modelVia_OBD, IsClosed]

theorem range_pieceVia_OBD (Q : SelectedSmoothCore74.{u, v} A) (ι : X → W.Carrier)
    (hι : ContMDiff (𝓡 3) W.model ∞ ι) (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x))
    (hιi : Injective ι) (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier) :
    range (Q.pieceVia_OBD ι hι hιb hιi Ψ).map = Ψ '' (ι '' A) :=
  Q.solid.range_toPieceVia_OBD ι hι hιb hιi Ψ

theorem pieceBoundary_pieceVia_OBD [T2Space X] (Q : SelectedSmoothCore74.{u, v} A)
    (ι : X → W.Carrier) (hι : ContMDiff (𝓡 3) W.model ∞ ι)
    (hιb : ∀ x, Bijective (mfderiv (𝓡 3) W.model ι x)) (hιi : Injective ι)
    (Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier) (hιo : Topology.IsOpenEmbedding ι) :
    FC39P0.pieceBoundary (Q.pieceVia_OBD ι hι hιb hιi Ψ) = frontier (Ψ '' (ι '' A)) := by
  refine (Q.solid.pieceBoundary_toPieceVia_OBD ι hι hιb hιi Ψ).trans ?_
  rw [image_frontier_of_isOpenEmbedding_OBD hιo Q.solid.isCompact_OBD]
  exact Ψ.toHomeomorph.image_frontier _

end SelectedSmoothCore74

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
