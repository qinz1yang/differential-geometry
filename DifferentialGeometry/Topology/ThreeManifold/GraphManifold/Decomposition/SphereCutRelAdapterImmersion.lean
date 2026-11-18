module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelAdapterDrill
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SourceTarget
public import DifferentialGeometry.Topology.Embedding.FiniteDimension
public import DifferentialGeometry.Topology.Manifold.Immersion
import all Mathlib.Geometry.Manifold.Immersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem isSmoothEmbedding_comp_of_partialInverses {C L₁ L₂ : CompactCarrier.{u}}
    (hk₁ : L₁.kind = .withBoundary) (hk₂ : L₂.kind = .withBoundary)
    {η₁ : L₁.Carrier → C.Carrier} {η₂ : L₂.Carrier → L₁.Carrier}
    (hη₁ : IsSmoothEmbedding L₁.model C.model ∞ η₁)
    (hη₂ : IsSmoothEmbedding L₂.model L₁.model ∞ η₂)
    (O₁ : PartialDiffeomorph C.model L₁.model C.Carrier L₁.Carrier ∞)
    (hO₁ : ∀ y, y ∈ O₁.source → η₁ (O₁ y) = y) (hO₁t : O₁.target = η₁ ⁻¹' O₁.source)
    (O₂ : PartialDiffeomorph L₁.model L₂.model L₁.Carrier L₂.Carrier ∞)
    (hO₂ : ∀ y, y ∈ O₂.source → η₂ (O₂ y) = y) (hO₂t : O₂.target = η₂ ⁻¹' O₂.source)
    (hcover : ∀ x, η₁ (η₂ x) ∈ O₁.source ∨ η₂ x ∈ O₂.source) :
    IsSmoothEmbedding L₂.model C.model ∞ (η₁ ∘ η₂) := by
  refine ⟨?_, hη₁.isEmbedding.comp hη₂.isEmbedding⟩
  obtain ⟨kC⟩ := C
  obtain ⟨k₁⟩ := L₁
  obtain ⟨k₂⟩ := L₂
  change k₁ = .withBoundary at hk₁
  change k₂ = .withBoundary at hk₂
  subst hk₁ hk₂
  cases kC with
  | closed => exact (IsSmoothEmbedding.comp_of_smoothBoundary hη₁ hη₂).isImmersion
  | withBoundary =>
    have h₁ := hη₁.isImmersion.isImmersionOfComplement_of_finrank_eq
      (C := EuclideanSpace ℝ (Fin 0)) (by simp)
    have h₂ := hη₂.isImmersion.isImmersionOfComplement_of_finrank_eq
      (C := EuclideanSpace ℝ (Fin 0)) (by simp)
    refine IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 0)) fun x => ?_
    rcases hcover x with hx | hx
    · have hxt : η₂ x ∈ O₁.target := by
        rw [hO₁t]
        exact hx
      have hev : O₁.symm ∘ η₂ =ᶠ[𝓝 x] η₁ ∘ η₂ := by
        filter_upwards [hη₂.contMDiff.continuous.continuousAt.preimage_mem_nhds
          (O₁.open_target.mem_nhds hxt)] with z hz
        exact PartialDiffeomorph.symm_apply_of_mem_target O₁ hO₁ hz
      exact (DifferentialGeometry.Topology.Manifold.isImmersionAtOfComplement_partialDiffeomorph_comp O₁.symm (h₂ x)
        hη₂.contMDiff.continuous.continuousAt hxt).congr_of_eventuallyEq hev
    · have hxt : x ∈ O₂.target := by
        rw [hO₂t]
        exact hx
      have hsx : O₂.symm x = η₂ x := PartialDiffeomorph.symm_apply_of_mem_target O₂ hO₂ hxt
      have hev : η₁ ∘ O₂.symm =ᶠ[𝓝 x] η₁ ∘ η₂ := by
        filter_upwards [O₂.open_target.mem_nhds hxt] with z hz
        change η₁ (O₂.symm z) = η₁ (η₂ z)
        rw [PartialDiffeomorph.symm_apply_of_mem_target O₂ hO₂ hz]
      have h₁x := h₁ (η₂ x)
      rw [← hsx] at h₁x
      exact (DifferentialGeometry.Topology.Manifold.isImmersionAtOfComplement_comp_partialDiffeomorph O₂.symm hxt
        h₁x).congr_of_eventuallyEq hev

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
