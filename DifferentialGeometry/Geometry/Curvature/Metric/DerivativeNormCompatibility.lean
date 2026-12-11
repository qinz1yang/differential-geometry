module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Covariant
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private def curvatureSlotEquiv : (k : ℕ) → Fin (4 + k) ≃ Fin (k + 4)
  | 0 => Equiv.refl _
  | k + 1 => Connection.TensorNabla.Naturality.frontExtendEquiv (curvatureSlotEquiv k)

private theorem curvCovDeriv_eq_iterCov_zero (g : SmoothRiemannianMetric I M) :
    curvCovDeriv g 0 = Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      (curvatureSlotEquiv 0) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) 0) := by
  change metricRm04 g =
    Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (Equiv.refl _) (metricRm04 g)
  exact (Tensor0SField.domDomCongr_refl (∞ : WithTop ℕ∞) (metricRm04 g)).symm

private theorem curvCovDeriv_eq_iterCov_succ (g : SmoothRiemannianMetric I M) (k : ℕ)
    (ih : curvCovDeriv g k = Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      (curvatureSlotEquiv k) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) k)) :
    curvCovDeriv g (k + 1) = Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      (curvatureSlotEquiv (k + 1)) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) (k + 1)) := by
  calc
    curvCovDeriv g (k + 1) = curvCovDerivStep g k (curvCovDeriv g k) :=
      curvCovDeriv_succ g k
    _ = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covStep g (k + 4) (curvCovDeriv g k) :=
      curvStep_eq_covStep g k (curvCovDeriv g k)
    _ = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covStep g (k + 4) (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (curvatureSlotEquiv k) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) k)) :=
      congrArg (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covStep g (k + 4)) ih
    _ = Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (Connection.TensorNabla.Naturality.frontExtendEquiv (curvatureSlotEquiv k))
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covStep g (4 + k) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) k)) :=
      DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.covStep_domDomCongr g (curvatureSlotEquiv k) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) k)
    _ = Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (curvatureSlotEquiv (k + 1)) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) (k + 1)) :=
      congrArg (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (Connection.TensorNabla.Naturality.frontExtendEquiv (curvatureSlotEquiv k)))
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_succ g 4 (metricRm04 g) k).symm

private theorem curvCovDeriv_eq_iterCov (g : SmoothRiemannianMetric I M) (k : ℕ) :
    curvCovDeriv g k = Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      (curvatureSlotEquiv k) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) k) := by
  induction k with
  | zero => exact curvCovDeriv_eq_iterCov_zero g
  | succ k ih => exact curvCovDeriv_eq_iterCov_succ g k ih

theorem curvatureDerivativeNorm_eq_curvDerivNorm
    (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M) :
    curvatureDerivativeNorm g k x = curvDerivNorm k g x := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal g basis hON
    intro i j
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h i j
  unfold curvatureDerivativeNorm DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SFiberNorm curvDerivNorm curvDerivNormSq
  rw [iteratedMetricCovariantDerivative_metricRm04At_eq_iteratedCurvatureTensor, iteratedCurvatureTensor_eq_iterCov,
    curvCovDeriv_eq_iterCov, Tensor0SField.domDomCongr_apply]
  exact congrArg Real.sqrt
    (DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_domDomCongr g x basis hinv (curvatureSlotEquiv k)
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 4 (metricRm04 g) k x)).symm

variable [CompleteSpace E] [SigmaCompactSpace M]

theorem curvatureDerivativesControlled_iff_curvDerivNorm {g : SmoothRiemannianMetric I M} {K : ℕ}
    {A : ℝ → ℝ} {w₀ : ℝ} :
    curvatureDerivativesControlled g K A w₀ ↔
      ∀ (p : M) (w r : ℝ), w₀ ≤ w → w < euclideanThreeUnitBallVolume →
        0 < r → ENNReal.ofReal r < curvatureRadius g p →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g p r →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf g p r,
          CurvatureOperator.Derivatives.curvDerivNorm k g q ≤ A w * (r ^ (k + 2))⁻¹ := by
  unfold curvatureDerivativesControlled
  simp only [curvatureDerivativeNorm_eq_curvDerivNorm]

end DifferentialGeometry.Geometry.Curvature
