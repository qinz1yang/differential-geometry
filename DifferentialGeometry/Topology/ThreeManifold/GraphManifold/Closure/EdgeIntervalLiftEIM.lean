import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpaceOCX
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
import DifferentialGeometry.Topology.Embedding.Diffeomorph
import DifferentialGeometry.Topology.Manifold.InteriorAtlas
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem isSmoothEmbedding_interiorChart_EIM (k : CarrierModel) {N : Type*} [TopologicalSpace N]
    [cN : ChartedSpace k.Space N] [IsManifold k.model ∞ N] [BoundarylessManifold k.model N]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {f : X → N} (hf : IsSmoothEmbedding (𝓡∂ 2) k.model ∞ f) :
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace k.model ∞ (M := N)
    let _ := DifferentialGeometry.Manifold.interiorIsManifold k.model ∞ (M := N)
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f := by
  intro c₂ m₂
  cases k with
  | closed =>
    exact @IsSmoothEmbedding.diffeomorph_comp ℝ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cN _ c₂ ∞ f
      m₂ hf (@DifferentialGeometry.Manifold.interiorAtlasDiffeomorph ℝ _ _ _ _ _ N _ _ cN
        (𝓡 3) ∞ _ _)
  | withBoundary =>
    exact hf.diffeomorph_comp_fromHalfSpace_OCX
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 3) ∞ (M := N))

theorem exists_interiorLift_isSmoothEmbedding_EIM (W : CompactCarrier.{u})
    (O : TopologicalSpace.Opens W.Carrier) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {φ : X → W.Carrier}
    (hφ : IsSmoothEmbedding (𝓡∂ 2) W.model ∞ φ) (hO : ∀ x, φ x ∈ W.pieceInterior O) :
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace W.model ∞
      (M := W.pieceInterior O)
    ∃ D : X → W.pieceInterior O, (∀ x, (D x : W.Carrier) = φ x) ∧
      IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ D := by
  have hD1 : IsSmoothEmbedding (𝓡∂ 2) W.model ∞
      (fun x => (⟨φ x, hO x⟩ : W.pieceInterior O)) :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen (𝓡∂ 2) W.model
      (W.pieceInterior O) _ hφ
  have hD2 := isSmoothEmbedding_interiorChart_EIM W.kind hD1
  intro _
  exact ⟨fun x => ⟨φ x, hO x⟩, fun x => rfl, hD2⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
