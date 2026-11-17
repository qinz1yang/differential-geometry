module

import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.SmoothSchoenflies
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Irreducible

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem sphereBoundsBall_euclidean (e : sphere (0 : E3) 1 → E3)
    (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) : SphereBoundsBall e := by
  obtain ⟨Φ, hΦ⟩ := ThreeManifold.smooth_schoenflies_three e he
  exact ⟨Φ.toPartialDiffeomorph, subset_univ _, hΦ⟩

end DifferentialGeometry.Topology.ThreeManifold
