module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Manifold

theorem flow_zero {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)}
    (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q)) (q : M) : Φ 0 q = q :=
  (Φ 0).injective (by
    change Φ 0 (Φ 0 q) = Φ 0 q
    rw [← hΦadd, add_zero])

theorem flow_apply_neg {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)}
    (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q)) (t : ℝ) (q : M) : Φ t (Φ (-t) q) = q := by
  rw [← hΦadd, add_neg_cancel, flow_zero hΦadd]

end DifferentialGeometry.Geometry.Manifold
