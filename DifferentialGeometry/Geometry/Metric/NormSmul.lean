module

public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem sqrt_metric_smul_tangent (g : SmoothRiemannianMetric I Q) (p : Q) (c : ℝ)
    (v : TangentSpace I p) :
    Real.sqrt (g.inner p (c • v) (c • v)) = |c| * Real.sqrt (g.inner p v v) := by
  have h : g.inner p (c • v) (c • v) = c ^ 2 * g.inner p v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end DifferentialGeometry
