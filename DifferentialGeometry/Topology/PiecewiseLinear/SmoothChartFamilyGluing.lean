/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import DifferentialGeometry.Topology.Manifold.Gluing.ChartFamily

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isManifold_of_isOpenEmbedding_of_charts
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {X : Type} [TopologicalSpace X] {J : Type}
    (U : TopologicalSpace.Opens M) (ι : M → X) (hι : IsOpenEmbedding (fun p : U => ι p.val))
    (κ : J → OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (hcov : ∀ x, x ∈ ι '' U ∨ ∃ j, x ∈ (κ j).source)
    (hκκ : ∀ j k, ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ((κ j).symm.trans (κ k))
      ((κ j).symm.trans (κ k)).source)
    (hfwd : ∀ j, ∀ m ∈ U, ι m ∈ (κ j).source →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun m => κ j (ι m)) m)
    (Θ : J → EuclideanHalfSpace 3 → M)
    (hbwd : ∀ j, ∀ y ∈ (κ j).target, (κ j).symm y ∈ ι '' U →
      Θ j y ∈ U ∧ (κ j).symm y = ι (Θ j y) ∧ ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Θ j) y) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) X,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ X ∧
        ∀ m ∈ U, ((𝓡∂ 3).IsBoundaryPoint (ι m) ↔ (𝓡∂ 3).IsBoundaryPoint m) :=
  DifferentialGeometry.Topology.Manifold.exists_isManifold_of_isOpenEmbedding_of_chartFamily
    (n := 3) U ι hι κ hcov hκκ hfwd Θ hbwd

end DifferentialGeometry.Topology.PiecewiseLinear
