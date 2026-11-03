module

public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SolidTorus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.ImmersionDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem nonempty_diffeomorph_of_range_eq {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    (F : solidTorusSet.{u} → W.Carrier) (hF : ContMDiff (𝓡∂ 3) W.model ∞ F) (hinj : Injective F)
    (hd : ∀ p, Injective (mfderiv (𝓡∂ 3) W.model F p)) (hrange : range F = range P.map) :
    Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯ P.Piece) := by
  change Nonempty (solidTorusSet.{u} ≃ₘ⟮
    (𝓡∂ 3 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3)),
    (𝓡∂ 3 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3))⟯ P.Piece)
  exact DifferentialGeometry.Topology.Manifold.nonempty_diffeomorph_of_injective_immersion
    (E := EuclideanSpace ℝ (Fin 3)) (H := EuclideanHalfSpace 3)
    (I := (𝓡∂ 3 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3)))
    (J := W.model) (K := (𝓡∂ 3 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanHalfSpace 3)))
    F hF hinj hd P.map P.smooth P.injective P.mfderiv_bijective hrange rfl rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
