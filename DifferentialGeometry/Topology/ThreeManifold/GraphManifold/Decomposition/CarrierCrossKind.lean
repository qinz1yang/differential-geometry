module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Piece

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W₀ W₁ : CompactCarrier.{u}}

theorem isSmoothEmbedding_comp_carrier_cross {EQ HQ : Type*} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*}
    [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q] (s₀ : EQ) (hs₀ : s₀ ≠ 0)
    (hs₀I : ∀ v, v + s₀ ∈ range IQ ↔ v ∈ range IQ)
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {φ : Q → W₀.Carrier} (hφ : IsSmoothEmbedding IQ W₀.model ∞ φ) :
    IsSmoothEmbedding IQ W₁.model ∞ (e ∘ φ) := by
  cases W₀ with
  | mk k₀ M₀ o₀ =>
    cases W₁ with
    | mk k₁ M₁ o₁ =>
      cases k₀ <;> cases k₁
      · exact hφ.diffeomorph_comp e
      · exact hφ.diffeomorph_comp_toHalfSpace s₀ hs₀ hs₀I e
      · exact hφ.diffeomorph_comp_fromHalfSpace e
      · exact hφ.diffeomorph_comp e

local instance diskCharts_OCX : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmooth_OCX : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

theorem isSmoothEmbedding_comp_carrier_cross_disk
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    {φ : ClosedCell 2 → W₀.Carrier} (hφ : IsSmoothEmbedding (𝓡∂ 2) W₀.model ∞ φ) :
    IsSmoothEmbedding (𝓡∂ 2) W₁.model ∞ (e ∘ φ) := by
  have hs₀ : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at h1
  have hs₀I : ∀ v : EuclideanSpace ℝ (Fin 2),
      v + EuclideanSpace.single 1 1 ∈ range (𝓡∂ 2) ↔ v ∈ range (𝓡∂ 2) := by
    intro v
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp
  exact isSmoothEmbedding_comp_carrier_cross (IQ := 𝓡∂ 2) _ hs₀ hs₀I e hφ

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
