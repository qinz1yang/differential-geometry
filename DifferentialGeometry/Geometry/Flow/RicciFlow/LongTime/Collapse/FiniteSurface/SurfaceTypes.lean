module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulSurface
public import DifferentialGeometry.Analysis.Order.WithTopENat
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.ClosedSurfaceType

public section

set_option autoImplicit false

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {Z : Type*} [MetricSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z]

theorem finiteSurface_types (o : ManifoldOrientation (𝓡 2) Z 2) {r : ℕ∞}
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : Z) (w : TangentSpace (𝓡 2) x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (k.inner x w w)))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    (CompactSpace Z ∧ (Nonempty (Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) ∨
      (Nonempty (Z ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ T2) ∧
        ∀ x (v w : TangentSpace (𝓡 2) x), k.sectionalCurvature x v w = 0))) ∨
    (NoncompactSpace Z ∧ (Nonempty (Z ≃ₜ E2) ∨ Nonempty (Z ≃ₜ AddCircle (1 : ℝ) × ℝ))) := by
  by_cases hc : CompactSpace Z
  · exact Or.inl ⟨hc, Perelman.Collapse.FiniteSurface.finiteSurface_sphere_or_flat_torus o (Analysis.two_le_coe_add_one_of_three_le hr) k hK⟩
  · have : NoncompactSpace Z := not_compactSpace_iff.mp hc
    exact Or.inr ⟨this, Comparison.FiniteSoul.nonempty_homeomorph_plane_or_cylinder_finite k hr hnorm hK
      (by simp) o⟩

theorem finiteSurface_homeomorph_types (o : ManifoldOrientation (𝓡 2) Z 2) {r : ℕ∞}
    (k : Bundle.ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : Z) (w : TangentSpace (𝓡 2) x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (k.inner x w w)))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w) :
    Nonempty (Z ≃ₜ S2) ∨
      (Nonempty (Z ≃ₜ T2) ∧ ∀ x (v w : TangentSpace (𝓡 2) x), k.sectionalCurvature x v w = 0) ∨
      Nonempty (Z ≃ₜ E2) ∨ Nonempty (Z ≃ₜ AddCircle (1 : ℝ) × ℝ) := by
  rcases finiteSurface_types o k hr hnorm hK with ⟨-, hS | ⟨hT, hflat⟩⟩ | ⟨-, h | h⟩
  · obtain ⟨Φ⟩ := hS
    exact Or.inl ⟨Φ.toHomeomorph⟩
  · obtain ⟨Φ⟩ := hT
    exact Or.inr (Or.inl ⟨⟨Φ.toHomeomorph⟩, hflat⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface
