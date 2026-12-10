module

public import DifferentialGeometry.Geometry.Metric.Pullback.Cross

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]

theorem pullbackMetricCross_pullbackMetricCross_symm
    (h : SmoothRiemannianMetric I X) (Φ : X ≃ₘ⟮I, J⟯ Y) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h Φ.symm) Φ = h := by
  rw [Diffeomorph.pullbackMetricCross_trans, Diffeomorph.self_trans_symm,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]

end DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
