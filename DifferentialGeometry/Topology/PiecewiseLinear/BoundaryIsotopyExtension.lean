/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.Manifold.BoundaryCollar.Homeomorph
import DifferentialGeometry.Topology.Manifold.BoundaryCollar.IsotopyExtension

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

theorem exists_homeomorph_of_boundary_isotopy
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (G : ℝ → BoundaryManifold (𝓡∂ 3) M ≃ₜ BoundaryManifold (𝓡∂ 3) M)
    (hG : Continuous (fun p : ℝ × BoundaryManifold (𝓡∂ 3) M => G p.1 p.2))
    (hGi : Continuous (fun p : ℝ × BoundaryManifold (𝓡∂ 3) M => (G p.1).symm p.2))
    (hG0 : G 0 = Homeomorph.refl _) :
    ∃ θ : M ≃ₜ M, θ '' (𝓡∂ 3).boundary M = (𝓡∂ 3).boundary M ∧
      ∀ b : BoundaryManifold (𝓡∂ 3) M, θ b.val = (G 1 b).val :=
  DifferentialGeometry.Manifold.BoundaryCollar.exists_homeomorph_of_boundary_isotopy
    (n := 3) G hG hGi hG0

end DifferentialGeometry.Topology.PiecewiseLinear
