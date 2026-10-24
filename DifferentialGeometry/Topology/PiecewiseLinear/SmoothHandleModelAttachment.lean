/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.Handle.SmoothStage
import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation
import DifferentialGeometry.Topology.PiecewiseLinear.ConcaveCornerChart
import DifferentialGeometry.Topology.PiecewiseLinear.SmoothChartFamilyGluing
import DifferentialGeometry.Topology.Handle.SmoothAttachment

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSmoothHandleStage_adjunction_of_modelCharts
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {A P : Type} [TopologicalSpace A] [TopologicalSpace P] [CompactSpace A] [CompactSpace P]
    [T2Space P] {i : A → P} (hi : IsClosedEmbedding i) {ψ : A → M} (hψ : IsClosedEmbedding ψ)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ext : P → Z}
    (hExt : IsClosedEmbedding Ext) {O : Set Z}
    (hHO : ∀ p ∈ O, p ∈ range Ext → p ∈ range (Ext ∘ i)) (hiO : ∀ z, Ext (i z) ∈ O)
    (hOcl : closure O ∩ range Ext ⊆ O) {V : Set M} (hV : IsOpen V) {θ : M → Z} {Θ : Z → M}
    (hθV : MapsTo θ V O) (hΘO : MapsTo Θ O V) (hΘθ : ∀ m ∈ V, Θ (θ m) = m)
    (hθΘ : ∀ p ∈ O, θ (Θ p) = p) (hΘi : ∀ z, Θ (Ext (i z)) = ψ z)
    (hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Z) ∞ θ V) (hΘs : ContMDiffOn 𝓘(ℝ, Z) (𝓡∂ 3) ∞ Θ O)
    {J : Type} (D : J → Set Z) (hD : ∀ j, IsOpen (D j))
    (Tg : J → Set (EuclideanHalfSpace 3)) (hTg : ∀ j, IsOpen (Tg j))
    (ζ : J → Z → EuclideanSpace ℝ (Fin 3)) (ζinv : J → EuclideanSpace ℝ (Fin 3) → Z)
    (hζ : ∀ j, ∀ p ∈ D j, p ∈ range Ext ∪ O → 0 ≤ ζ j p 0 ∧ toHalfSpace (ζ j p) ∈ Tg j)
    (hζinv : ∀ j, ∀ y ∈ Tg j, ζinv j y.val ∈ D j ∧ ζinv j y.val ∈ range Ext ∪ O)
    (hleft : ∀ j, ∀ p ∈ D j, p ∈ range Ext ∪ O → ζinv j (ζ j p) = p)
    (hright : ∀ j, ∀ y ∈ Tg j, ζ j (ζinv j y.val) = y.val)
    (hζc : ∀ j, ContinuousOn (ζ j) (D j ∩ (range Ext ∪ O)))
    (hζinvc : ∀ j, ContinuousOn (fun y : EuclideanHalfSpace 3 => ζinv j y.val) (Tg j))
    {Rim : Set Z} (hRim : Rim ⊆ range Ext)
    (hA : ∀ j, ∀ y ∈ Tg j, ζinv j y.val ∉ Rim →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Z) ∞ (fun y : EuclideanHalfSpace 3 => ζinv j y.val) y)
    (hB : ∀ j, ∀ p ∈ D j, p ∈ range Ext ∪ O → p ∉ Rim → ContDiffAt ℝ ∞ (ζ j) p)
    (ρ : Z → J) (hρ : ∀ j, ∀ p ∈ D j, p ∈ Rim → j = ρ p) (hDcov : ∀ b, ∃ j, Ext b ∈ D j)
    {Fr : Set P} (hFr : ∀ j b, Ext b ∈ D j → (ζ j (Ext b) 0 = 0 ↔ b ∈ Fr)) :
    IsSmoothHandleStage (AdjunctionSpace i ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ) ∪ adjunctionCell i ψ '' Fr) :=
  isSmoothHandleStage_adjunction_of_collared_boundaryEmbedding hi hψ hExt hHO hiO hOcl hV hθV
    hΘO hΘθ hθΘ hΘi hθs hΘs D hD Tg hTg ζ ζinv hζ hζinv hleft hright hζc hζinvc hRim hA hB
    ρ hρ hDcov hFr

end DifferentialGeometry.Topology.PiecewiseLinear
