module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

open scoped _root_.Manifold ContDiff

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem curvDerivNormSq_localPullMetric
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (j : ℕ) (z : M) :
    curvDerivNormSq j (localPullMetric g f hf) z = curvDerivNormSq j g (f z) := by
  have heq := congrArg (fun t : ℝ => t ^ 2)
    (curvDerivNorm_localPullMetric g f hf j z)
  simpa only [curvDerivNorm, curvDerivNormSq,
    Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg _ _ _ _)] using heq

theorem curvDerivNormSq_localPullMetric_scaleMetric
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f)
    {q : ℝ} (hq : 0 < q) (j : ℕ) (z : M) :
    curvDerivNormSq j (localPullMetric (scaleMetric q hq h) f hf) z =
      q⁻¹ ^ (j + 2) * curvDerivNormSq j h (f z) := by
  rw [curvDerivNormSq_localPullMetric, curvDerivNormSq_scaleMetric]

theorem curvDerivNormSq_eq_of_scaled_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f)
    {q : ℝ} (hq : 0 < q)
    (hmetric : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w = q * h.inner (f y) (mfderiv I J f y v) (mfderiv I J f y w))
    (j : ℕ) (z : M) :
    curvDerivNormSq j h (f z) = q ^ (j + 2) * curvDerivNormSq j g z := by
  have hg : g = localPullMetric (scaleMetric q hq h) f hf := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner, scaleMetric_inner]
    exact hmetric y v w
  rw [hg, curvDerivNormSq_localPullMetric, curvDerivNormSq_scaleMetric,
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, one_mul]

theorem curvDerivNormSq_le_of_scaled_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f)
    {q : ℝ} (hq : 0 < q)
    (hmetric : ∀ (y : M) (v w : TangentSpace I y),
      g.inner y v w = q * h.inner (f y) (mfderiv I J f y v) (mfderiv I J f y w))
    {z : M} {x : N} (hpoint : f z = x) {j : ℕ} {B : ℝ}
    (hbound : curvDerivNormSq j g z ≤ B) :
    curvDerivNormSq j h x ≤ q ^ (j + 2) * B := by
  rw [← hpoint, curvDerivNormSq_eq_of_scaled_local_isometry g h f hf hq hmetric]
  exact mul_le_mul_of_nonneg_left hbound (pow_nonneg hq.le _)

end DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

namespace DifferentialGeometry.Geometry.Curvature

open scoped _root_.Manifold ContDiff

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem metricScalarAt_localPullMetric_scaleMetric [I.Boundaryless] [J.Boundaryless]
    (h : SmoothRiemannianMetric J N) (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f)
    {q : ℝ} (hq : 0 < q) (z : M) :
    metricScalarAt (localPullMetric (scaleMetric q hq h) f hf) z =
      q⁻¹ * metricScalarAt h (f z) := by
  rw [metricScalarAt_localPull, metricScalarAt_scaleMetric]

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

open Filter
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_curvDerivNorm_bound_on_riemannianBallOf {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (p : M) (j : ℕ)
    (R : ℝ) : ∃ C : ℝ, ∀ y ∈ riemannianBallOf g p R, curvDerivNorm j g y ≤ C := by
  have hg : RiemannianMetricComplete (I := I) g :=
    (riemannianMetricComplete_iff_completeSpace hmetric).mpr inferInstance
  have hfun : (fun y => curvDerivNorm j g y) = curvatureDerivativeNorm g j :=
    funext fun y => (curvatureDerivativeNorm_eq_curvDerivNorm g j y).symm
  have hcont : Continuous (fun y => curvDerivNorm j g y) := by
    rw [hfun]
    exact continuous_curvatureDerivativeNorm g j
  obtain ⟨C, hC⟩ := (hg.closedEBall_isCompact p R).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨C, fun y hy => ?_⟩
  have hy' : y ∈ riemannianClosedBallOf g p R := by
    change riemannianEDistOf g p y < ENNReal.ofReal R at hy
    exact le_of_lt hy
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC y hy')

end DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
