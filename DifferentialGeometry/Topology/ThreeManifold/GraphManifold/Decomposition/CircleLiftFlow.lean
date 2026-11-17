module

public import DifferentialGeometry.Topology.Manifold.BoundaryTangentFlow.CircleRotation
public import DifferentialGeometry.Topology.Manifold.BoundaryTangentFlow.Flow
public import DifferentialGeometry.Topology.Manifold.BoundaryTangentFlow.CircleLiftField

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_circleLiftFlow_of_boundary_submersion {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    (p : M → Circle) (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
    (hsub : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) p q))
    (hbd : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → ∃ γ : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ ∧ γ 0 = q ∧ (∀ t, (𝓡∂ 3).IsBoundaryPoint (γ t)) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (p ∘ γ) 0 ≠ 0) :
    ∃ Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun x : ℝ × M => Φ x.1 x.2) ∧
      (∀ q, Φ 0 q = q) ∧ (∀ s t q, Φ (s + t) q = Φ s (Φ t q)) ∧
      ∀ t q, p (Φ t q) = Circle.exp t * p q := by
  obtain ⟨X, hX, htan, hXp⟩ := DifferentialGeometry.Manifold.BoundaryTangentFlow.exists_circleLiftField_of_boundary_submersion p hp hsub hbd
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦX⟩ := Manifold.BoundaryTangentFlow.exists_flow_of_boundary_curve_tangent_field (n := 2) X hX htan
  refine ⟨Φ, hΦ, hΦ0, hΦadd, fun t q => ?_⟩
  have h := DifferentialGeometry.Manifold.BoundaryTangentFlow.circle_apply_eq_circleExp_mul_of_isMIntegralCurve
    (hp.mdifferentiable (by simp)) hXp (hΦX q) t
  rwa [hΦ0] at h

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
