import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Positivity.PositiveDefinitePerturbation
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.RicciIdentity.MixedComponents
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TensorRS
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifference
import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.RankOneTwo
import DifferentialGeometry.Geometry.Curvature.Bounds.QuadraticForm
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Calculus.CovariantDerivative
import DifferentialGeometry.Geometry.Operator.Family.Basic
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Curry.FiniteNorm
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite

set_option autoImplicit false

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Tensor.RSTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem metricCauchySchwarzBound_of_unit_self_bound
    (q : SmoothRiemannianMetric I M)
    (A : ∀ x : M, TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] ℝ)
    (hsymm : ∀ (x : M) (v w : TangentSpace I x),
      A x v w = A x w v)
    {δ : ℝ}
    (hunit : ∀ (x : M) (u : TangentSpace I x),
      q.inner x u u = 1 → |A x u u| ≤ δ) :
    metricCauchySchwarzBound (I := I) (M := M) q A δ := by
  intro x v w
  let Q : Tensor02At (I := I) (M := M) x :=
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
      (biForm₂ToModel (TangentSpace I x) (A x))
  have hQeval (z₁ z₂ : TangentSpace I x) :
      Q (vec2 (I := I) z₁ z₂) = A x z₁ z₂ := by
    change Tensor0SSpace.eval Q (vec2 (I := I) z₁ z₂) = A x z₁ z₂
    rw [Tensor0SSpace.eval_fiber_equiv_symm, biForm₂ToModel_apply]
    rfl
  have hdiag (z : TangentSpace I x) :
      |A x z z| ≤ δ * q.inner x z z := by
    rw [← hQeval z z]
    apply tensor02_quadForm_abs_le_of_unit_bound q Q
    intro u hu
    rw [hQeval u u]
    exact hunit x u hu
  have hpair (u z : TangentSpace I x)
      (hu : q.inner x u u = 1) (hz : q.inner x z z = 1) :
      |A x u z| ≤ δ := by
    have hpolar :
        (4 : ℝ) * A x u z =
          A x (u + z) (u + z) - A x (u - z) (u - z) := by
      simp only [map_add, map_sub, add_apply,
        sub_apply]
      rw [hsymm x z u]
      ring
    have habs :
        |(4 : ℝ) * A x u z| ≤
          |A x (u + z) (u + z)| + |A x (u - z) (u - z)| := by
      rw [hpolar]
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (A x (u + z) (u + z)) 0
          (A x (u - z) (u - z)))
    have hsum := add_le_add (hdiag (u + z)) (hdiag (u - z))
    have hmetric :
        q.inner x (u + z) (u + z) + q.inner x (u - z) (u - z) = 4 := by
      simp only [map_add, map_sub, add_apply,
        sub_apply]
      rw [q.symm x z u, hu, hz]
      ring
    calc
      |A x u z| = (1 / 4 : ℝ) * |(4 : ℝ) * A x u z| := by
        rw [abs_mul]
        norm_num
        ring
      _ ≤ (1 / 4 : ℝ) *
          (|A x (u + z) (u + z)| + |A x (u - z) (u - z)|) :=
        mul_le_mul_of_nonneg_left habs (by norm_num)
      _ ≤ (1 / 4 : ℝ) *
          (δ * q.inner x (u + z) (u + z) +
            δ * q.inner x (u - z) (u - z)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = δ := by rw [← mul_add, hmetric]; ring
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hvpos : 0 < q.inner x v v := q.pos x v hv
  have hwpos : 0 < q.inner x w w := q.pos x w hw
  let rv : ℝ := Real.sqrt (q.inner x v v)
  let sw : ℝ := Real.sqrt (q.inner x w w)
  have hrvpos : 0 < rv := by simpa [rv] using Real.sqrt_pos.mpr hvpos
  have hswpos : 0 < sw := by simpa [sw] using Real.sqrt_pos.mpr hwpos
  have hrv_sq : rv * rv = q.inner x v v := by
    simpa [rv, pow_two] using Real.sq_sqrt hvpos.le
  have hsw_sq : sw * sw = q.inner x w w := by
    simpa [sw, pow_two] using Real.sq_sqrt hwpos.le
  let u : TangentSpace I x := rv⁻¹ • v
  let z : TangentSpace I x := sw⁻¹ • w
  have hu : q.inner x u u = 1 := by
    rw [show u = rv⁻¹ • v from rfl, metric_smul2, ← hrv_sq]
    field_simp [hrvpos.ne']
  have hz : q.inner x z z = 1 := by
    rw [show z = sw⁻¹ • w from rfl, metric_smul2, ← hsw_sq]
    field_simp [hswpos.ne']
  have hvscale : rv • u = v := by simp [u, hrvpos.ne']
  have hwscale : sw • z = w := by simp [z, hswpos.ne']
  have hval : A x v w = rv * sw * A x u z := by
    rw [← hvscale, ← hwscale]
    simp [smul_eq_mul]
    ring
  have habsval : |A x v w| = rv * sw * |A x u z| := by
    rw [hval, abs_mul, abs_mul, abs_of_pos hrvpos, abs_of_pos hswpos]
  rw [habsval]
  calc
    rv * sw * |A x u z| ≤ rv * sw * δ :=
      mul_le_mul_of_nonneg_left (hpair u z hu hz)
        (mul_nonneg hrvpos.le hswpos.le)
    _ = δ * Real.sqrt (q.inner x v v) * Real.sqrt (q.inner x w w) := by
      simp only [rv, sw]
      ring

end DifferentialGeometry.Analysis.Spectral.MetricRealization
