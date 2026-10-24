/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates
import DifferentialGeometry.Topology.Manifold.PartialChartEmbedding
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Atlas
import DifferentialGeometry.Topology.Manifold.Boundary.PlaneChart

open Set Metric Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isSmoothEmbedding_plane_boundary_subset
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {O : Set M} (hO : IsOpen O) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) (hxO : x ∈ O) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → M, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f ∧
      range f ⊆ (𝓡∂ 3).boundary M ∧ range f ⊆ O := by
  exact DifferentialGeometry.Topology.Manifold.exists_isSmoothEmbedding_plane_boundary_subset
    (m := 2) hO hx hxO

end DifferentialGeometry.Topology.PiecewiseLinear
