module

public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.Applications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold.SmoothApproximation

variable {n : ℕ}
  {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (n + 1)) A]
  [IsManifold (𝓡∂ (n + 1)) ∞ A] [T2Space A] [CompactSpace A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (n + 1)) B]
  [IsManifold (𝓡∂ (n + 1)) ∞ B]

theorem nonempty_diffeomorph_of_diffeomorph_of_boundary_eq_empty {k : ℕ} (hk : 1 ≤ k)
    (h : A ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ B) (hb : (𝓡∂ (n + 1)).boundary A = ∅) :
    Nonempty (A ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ B) :=
  nonempty_diffeomorph_of_diffeomorph_smooth_near_boundary hk h isOpen_empty hb.subset
    contMDiffOn_empty

end DifferentialGeometry.Topology.Manifold.SmoothApproximation
