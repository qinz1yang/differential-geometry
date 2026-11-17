module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.Embedding.CrossModelPartial
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.ConnectedInterior
public import Mathlib.Geometry.Manifold.SmoothEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Topology.ThreeManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

theorem isImmersion_carrier_partialDiffeomorph_comp {W : CompactCarrier.{u}}
    {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
    [IsManifold IQ ∞ Q] (s₀ : EQ) (hs₀ : s₀ ≠ 0)
    (hs₀I : ∀ v, v + s₀ ∈ range IQ ↔ v ∈ range IQ)
    {N₀ : Type*} [TopologicalSpace N₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₀]
    (Θ : PartialDiffeomorph (𝓡 3) W.model N₀ W.Carrier ∞) {f : Q → N₀}
    (hf : IsImmersion IQ (𝓡 3) ∞ f) (hsrc : ∀ y, f y ∈ Θ.source) :
    IsImmersion IQ W.model ∞ (Θ ∘ f) := by
  cases W with
  | mk k M o =>
    cases k
    · exact hf.partialDiffeomorph_comp Θ hsrc
    · exact hf.partialDiffeomorph_comp_toHalfSpace s₀ hs₀ hs₀I Θ hsrc

section InteriorSubtype

variable {W : CompactCarrier.{u}}

local instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (W.pieceInterior ⊤) :=
  DifferentialGeometry.Manifold.interiorChartedSpace W.model ∞

local instance : IsManifold (𝓡 3) ∞ (W.pieceInterior ⊤) :=
  DifferentialGeometry.Manifold.interiorIsManifold W.model ∞

theorem isSmoothEmbedding_subtype_val_comp [ConnectedSpace W.Carrier]
    {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
    [IsManifold IQ ∞ Q] (s₀ : EQ) (hs₀ : s₀ ≠ 0)
    (hs₀I : ∀ v, v + s₀ ∈ range IQ ↔ v ∈ range IQ) {f : Q → W.pieceInterior ⊤}
    (hf : IsSmoothEmbedding IQ (𝓡 3) ∞ f) :
    IsSmoothEmbedding IQ W.model ∞ (Subtype.val ∘ f) := by
  have hne : (W.pieceInterior ⊤ : Set W.Carrier).Nonempty := by
    have h := (DifferentialGeometry.Topology.Manifold.dense_manifold_interior
      (I := W.model) (M := W.Carrier)).nonempty
    simpa [DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.pieceInterior,
      DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.interior,
      DifferentialGeometry.Manifold.intrinsicInterior] using h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ι, hsrc, hval⟩ :=
    letI : Nonempty ↥(W.pieceInterior ⊤) := ⟨⟨x, hx⟩⟩
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_pieceInterior
      W.model (W.pieceInterior ⊤)
  have hιf : IsImmersion IQ W.model ∞ (ι ∘ f) :=
    isImmersion_carrier_partialDiffeomorph_comp (W := W) (s₀ := s₀) hs₀ hs₀I (Θ := ι)
      hf.isImmersion (fun y => by rw [hsrc]; trivial)
  have hfun : (ι ∘ f) = Subtype.val ∘ f := by
    funext x
    exact hval (f x)
  refine ⟨?_, Topology.IsEmbedding.subtypeVal.comp hf.isEmbedding⟩
  rw [← hfun]
  exact hιf

end InteriorSubtype

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier
