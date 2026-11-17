module

public import DifferentialGeometry.Geometry.Metric.Pullback.Cross

@[expose] public section

noncomputable section

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]

theorem Diffeomorph.pullbackMetricCross_pullbackMetricCross_symm
    (h : SmoothRiemannianMetric I X) (Φ : X ≃ₘ⟮I, J⟯ Y) :
    Diffeomorph.pullbackMetricCross
        (Diffeomorph.pullbackMetricCross h Φ.symm) Φ = h := by
  rw [Diffeomorph.pullbackMetricCross_trans, Diffeomorph.self_trans_symm,
    Diffeomorph.pullbackMetricCross_refl]

end DifferentialGeometry
