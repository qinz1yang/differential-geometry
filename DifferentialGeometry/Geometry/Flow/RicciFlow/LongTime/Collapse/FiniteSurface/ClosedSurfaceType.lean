import DifferentialGeometry.Geometry.Curvature.Surface.PeriodicGaussBonnetBinding
import DifferentialGeometry.Geometry.Curvature.Surface.PositiveCurvatureSphere
import DifferentialGeometry.Geometry.Exponential.Flat.FlatTorusSmooth
import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectionalSurface
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.ClosedSurfaceType
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Curvature.Surface.PositiveCurvatureSphere

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

theorem finiteSurface_sphere_or_flat_torus (o : ManifoldOrientation (𝓡 2) Z 2) {n : ℕ∞ω}
    (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    Nonempty (Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
      (Nonempty (Z ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ∧
        ∀ x (v w : TangentSpace (𝓡 2) x), k.sectionalCurvature x v w = 0) := by
  rcases MetricSmoothing.exists_smooth_flat_or_scalar_pos_of_finite_metric_dim_two (I := 𝓡 2)
      (by simp) hn k hK with ⟨h, hflat⟩ | ⟨h, hpos⟩
  · obtain ⟨Φ⟩ := ClosedSurface.nonempty_diffeomorph_torus_of_rm04_eq_zero o h hflat
    exact Or.inr ⟨⟨Φ⟩,
      Bundle.ContMDiffRiemannianMetric.sectionalCurvature_eq_zero_of_diffeomorph_addCircle_prod
        (by simp) k hn Φ.symm hK⟩
  · exact Or.inl (ClosedSurface.nonempty_diffeomorph_sphere_of_scalar_pos o h hpos)

theorem finiteSurface_sphere_or_torus (o : ManifoldOrientation (𝓡 2) Z 2) {n : ℕ∞ω}
    (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    Nonempty (Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
      Nonempty (Z ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) :=
  (finiteSurface_sphere_or_flat_torus o hn k hK).imp id And.left

theorem finiteSurface_sphere_of_sectionalCurvature_pos (o : ManifoldOrientation (𝓡 2) Z 2)
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w)
    {x₀ : Z} {v₀ w₀ : TangentSpace (𝓡 2) x₀} (hpos : 0 < k.sectionalCurvature x₀ v₀ w₀) :
    Nonempty (Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1) := by
  rcases finiteSurface_sphere_or_flat_torus o hn k hK with hS | ⟨-, hflat⟩
  · exact hS
  · exact absurd (hflat x₀ v₀ w₀) hpos.ne'

end DifferentialGeometry.Geometry.Collapse
