module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

public section

set_option autoImplicit false
noncomputable section
open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricCovDerivStep_scaleMetric (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (a : ℕ)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (a + 2)) :
    metricCovDerivStep (scaleMetric c hc g) a A = metricCovDerivStep g a A := by
  apply DFunLike.ext
  intro x
  rw [metricCovDerivStep_apply, metricCovDerivStep_apply, lcConn_scaleMetric]

theorem tensor02CovDeriv_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 2) (a : ℕ) :
    Bounds.tensor02CovDeriv A (scaleMetric c hc g) a = Bounds.tensor02CovDeriv A g a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change metricCovDerivStep (scaleMetric c hc g) a
      (Bounds.tensor02CovDeriv A (scaleMetric c hc g) a) =
      metricCovDerivStep g a (Bounds.tensor02CovDeriv A g a)
    rw [ih, metricCovDerivStep_scaleMetric]

theorem tensor02CovDerivNormWith_smul (gcov gnorm : SmoothRiemannianMetric I M)
    (c : ℝ) (A : Tensor0SField (I := I) (M := M) (n := ∞) 2) (a : ℕ) (x : M) :
    Bounds.tensor02CovDerivNormWith a (c • A) gcov gnorm x =
      |c| * Bounds.tensor02CovDerivNormWith a A gcov gnorm x := by
  simp only [Bounds.tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field,
    covDerivOfField_smul, ContMDiffSection.coe_smul, Pi.smul_apply]
  exact TensorInner.Tensor0S.sqrt_normSq0S_smul gnorm x (a + 2) c _

theorem tensor02CovDerivNormWith_scaleMetric (gcov gnorm : SmoothRiemannianMetric I M)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 2) (a : ℕ) (x : M) :
    Bounds.tensor02CovDerivNormWith a A (scaleMetric c hc gcov) (scaleMetric d hd gnorm) x =
      (Real.sqrt d)⁻¹ ^ (a + 2) * Bounds.tensor02CovDerivNormWith a A gcov gnorm x := by
  unfold Bounds.tensor02CovDerivNormWith
  rw [tensor02CovDeriv_scaleMetric, TensorInner.Tensor0S.normSq0S_scale,
    Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hd.le) _)]
  congr 1
  have heq : d⁻¹ = ((Real.sqrt d)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hd.le]
  rw [heq, pow_right_comm, Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg d)) _)]

end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
