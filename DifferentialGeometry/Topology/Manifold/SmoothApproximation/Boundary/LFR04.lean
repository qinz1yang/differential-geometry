import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.Collar.Straighten
import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.Applications
import DifferentialGeometry.Topology.Manifold.SmoothApproximation.SmoothDiffeomorph

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold.SmoothApproximation

theorem nonempty_diffeomorph_of_diffeomorph_boundary {n : ℕ}
    {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (n + 1)) A]
    [IsManifold (𝓡∂ (n + 1)) ∞ A] [T2Space A] [CompactSpace A]
    {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (n + 1)) B]
    [IsManifold (𝓡∂ (n + 1)) ∞ B]
    {k : ℕ} (hk : 2 ≤ k) (h : A ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ B) :
    Nonempty (A ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ B) := by
  obtain ⟨h', O', hO', hbO', hsm⟩ := exists_diffeomorph_one_smooth_near_boundary hk h
  exact nonempty_diffeomorph_of_diffeomorph_smooth_near_boundary le_rfl h' hO' hbO' hsm

theorem nonempty_diffeomorph_Icc_of_diffeomorph_two {A : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 1) A] [IsManifold (𝓡∂ 1) ∞ A] [T2Space A] [CompactSpace A]
    (h : A ≃ₘ^2⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1) :
    Nonempty (A ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1) := by
  let _ : ChartedSpace (EuclideanHalfSpace (0 + 1)) A :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) A)
  have : IsManifold (𝓡∂ (0 + 1)) ∞ A := inferInstanceAs (IsManifold (𝓡∂ 1) ∞ A)
  let _ : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1))
  have : IsManifold (𝓡∂ (0 + 1)) ∞ (Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1))
  exact nonempty_diffeomorph_of_diffeomorph_boundary (n := 0) le_rfl h

end DifferentialGeometry.Topology.Manifold.SmoothApproximation
