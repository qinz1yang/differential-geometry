module

public import DifferentialGeometry.Topology.Manifold.AddCircle.Circle
public import DifferentialGeometry.Topology.Embedding.Sphere
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Manifold
open scoped ContDiff Manifold Topology

namespace AddCircle

attribute [local instance] finrank_real_complex_fact'

theorem isSmoothEmbedding_diffeomorphCircle_plane :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun θ : AddCircle (1 : ℝ) => ((diffeomorphCircle θ : Circle) : ℂ)) := by
  have hA : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (diffeomorphCircle : AddCircle (1 : ℝ) → Circle) :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      diffeomorphCircle.isLocalDiffeomorph diffeomorphCircle.injective
  exact (isSmoothEmbedding_coe_sphere (E := ℂ) (n := 1)).comp_of_boundarylessManifold hA (by simp)

end AddCircle
