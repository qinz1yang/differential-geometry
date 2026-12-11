module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction

public section

set_option autoImplicit false
noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem curvDerivNormSq_restrictOpen (g : SmoothRiemannianMetric I M) (U : Opens M) (k : ℕ)
    (x : U) : curvDerivNormSq k (g.restrictOpen U) x = curvDerivNormSq k g (x : M) := by
  have h : curvCovDeriv (g.restrictOpen U) k x = curvCovDeriv g k (x : M) := by
    ext slots
    exact curvCovDeriv_restrictOpen g U k x slots
  unfold curvDerivNormSq
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_restrictOpen_apply, h]

end DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
