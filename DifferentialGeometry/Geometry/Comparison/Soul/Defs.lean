module

public import Batteries.Tactic.Alias
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import DifferentialGeometry.Geometry.Geodesic.Convex
public import DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.Pointwise

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry

section ExplicitData

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

structure GeodesicPreservingSoul
    (gN : SmoothRiemannianMetric IN N)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) : Prop where
  nonempty : Nonempty N
  compactSpace : CompactSpace N
  connectedSpace : ConnectedSpace N
  boundaryless : BoundarylessManifold IN N
  isSmoothEmbedding : IsSmoothEmbedding IN I ∞ iota
  isometricImmersion : IsRiemannianIsometricImmersion gN gM iota
  totallyConvex : isTotallyConvex gM (Set.range iota)
  preservesGeodesics : preservesGeodesics gN gM iota

structure Soul
    (gN : SmoothRiemannianMetric IN N)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) : Prop where
  nonempty : Nonempty N
  compactSpace : CompactSpace N
  connectedSpace : ConnectedSpace N
  boundaryless : BoundarylessManifold IN N
  isSmoothEmbedding : IsSmoothEmbedding IN I ∞ iota
  isometricImmersion : IsRiemannianIsometricImmersion gN gM iota
  totallyConvex : isTotallyConvex gM (Set.range iota)
  vanishingSecondFundamentalForm :
    isometricImmersion.hasVanishingSecondFundamentalForm

end ExplicitData

def isSoul {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (S : Set M) : Prop :=
  ∃ (d : ℕ) (c : ChartedSpace (EuclideanSpace ℝ (Fin d)) S),
    letI := c
    ∃ (m : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ S),
      letI := m
      ∃ gS : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) S,
        Soul gS g (Subtype.val : S → M)

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

@[reducible] alias GeodesicPreservingSoulData := DifferentialGeometry.Geometry.GeodesicPreservingSoul
@[reducible] alias VanishingSecondFundamentalFormSoulData := DifferentialGeometry.Geometry.Soul
end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.GeodesicPreservingSoulData

@[reducible] alias mk := DifferentialGeometry.Geometry.GeodesicPreservingSoul.mk
end DifferentialGeometry.Geometry.GeodesicPreservingSoulData

namespace DifferentialGeometry.Geometry.VanishingSecondFundamentalFormSoulData

@[reducible] alias mk := DifferentialGeometry.Geometry.Soul.mk

end DifferentialGeometry.Geometry.VanishingSecondFundamentalFormSoulData
