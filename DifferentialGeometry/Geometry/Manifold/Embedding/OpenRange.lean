module

public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.ImmersionRange
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Manifold

variable {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

theorem exists_diffeomorph_onto_open_of_isSmoothEmbedding
    (f : M → N) (U : Opens M)
    (hemb : _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x)) :
    ∃ (V : Opens N) (Φ : Diffeomorph (𝓡 3) (𝓡 3) U V ∞),
      ∀ x : U, ((Φ x : V) : N) = f x := by
  let V : Opens N :=
    ⟨Set.range (fun x : U => f x),
      _root_.Manifold.isOpen_range_of_isSmoothEmbedding
        (I := 𝓡 3) (J := 𝓡 3) rfl hemb⟩
  let f' : U → V := fun x => ⟨f x, x, rfl⟩
  have hf' : _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ f' :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
      (𝓡 3) (𝓡 3) V f' hemb
  have hsurj : Function.Surjective f' := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  exact ⟨V, hf'.diffeomorphOfSurjective hsurj, fun x => rfl⟩

end DifferentialGeometry.Geometry.Manifold

end
