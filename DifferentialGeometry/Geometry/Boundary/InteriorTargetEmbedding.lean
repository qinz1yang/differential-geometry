module

public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
public import DifferentialGeometry.Geometry.Boundary.InteriorCompletion
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup

attribute [local instance] interiorCharted interiorManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isSmoothEmbedding_toInterior_aux (W : CompactCarrier.{0}) {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace E3 N₀] [IsManifold (𝓡 3) ∞ N₀]
    (D : (W.pieceInterior ⊤) ≃ₘ⟮W.model, 𝓡 3⟯ N₀)
    (φ : M → W.Carrier) (hφ : IsSmoothEmbedding I W.model ∞ φ)
    (hr : ∀ p, φ p ∈ (W.pieceInterior ⊤ : Set W.Carrier)) :
    IsSmoothEmbedding I (𝓡 3) ∞ (fun p => D ⟨φ p, hr p⟩) := by
  have hr' : ∀ p, φ p ∈ (W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) := hr
  have hopen : IsSmoothEmbedding I W.model ∞
      (fun p => (⟨φ p, hr' p⟩ : (W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier))) :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen _ _ _ _ hφ
  cases W with
  | mk k C o =>
    cases k
    · exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp I _ _ hopen D
    · exact hopen.diffeomorph_comp_fromHalfSpace D

theorem isSmoothEmbedding_toInterior (W : CompactCarrier.{0}) {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (φ : M → W.Carrier) (hφ : IsSmoothEmbedding I W.model ∞ φ)
    (hr : ∀ p, φ p ∈ (W.pieceInterior ⊤ : Set W.Carrier)) :
    IsSmoothEmbedding I (𝓡 3) ∞ (fun p => (⟨φ p, hr p⟩ : W.pieceInterior ⊤)) :=
  isSmoothEmbedding_toInterior_aux W (N₀ := W.pieceInterior ⊤)
    (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph W.model ∞) φ hφ hr

end DifferentialGeometry.Geometry.Boundary
