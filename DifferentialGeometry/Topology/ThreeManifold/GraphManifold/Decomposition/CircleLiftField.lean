module

public import DifferentialGeometry.Topology.Manifold.BoundaryTangentFlow.CircleLiftField

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_circleLiftField_of_boundary_submersion {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    (p : M → Circle) (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
    (hsub : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) p q))
    (hbd : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → ∃ γ : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ ∧ γ 0 = q ∧ (∀ t, (𝓡∂ 3).IsBoundaryPoint (γ t)) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (p ∘ γ) 0 ≠ 0) :
    ∃ X : (q : M) → TangentSpace (𝓡∂ 3) q,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q, (𝓡∂ 3).IsBoundaryPoint q → ∃ γ : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ ∧ γ 0 = q ∧ (∀ t, (𝓡∂ 3).IsBoundaryPoint (γ t)) ∧
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0 1 = X q) ∧
      ∀ q, mfderiv (𝓡∂ 3) (𝓡 1) p q (X q) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp t * p q) 0 1 :=
  DifferentialGeometry.Manifold.BoundaryTangentFlow.exists_circleLiftField (n := 2) p hp hsub hbd

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
