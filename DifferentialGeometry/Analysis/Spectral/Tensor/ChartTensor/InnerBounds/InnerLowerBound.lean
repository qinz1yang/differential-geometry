import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.Cases
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerJointCont
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelBound
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Metric
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.InnerProduct
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Analysis.InnerProductSpace.UniformQuadraticForm

open DifferentialGeometry.TensorMetric
  (tensorInnerPointwise
    tensorInnerPointwise_eq_zero_iff
    tensorInnerPointwise_nonneg)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Metric
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section TwistInvertible

noncomputable def chartRSTwistInv
    (α : M) (b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    TensorRSModel r s ℝ E :=
  (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)).comp <|
    T.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))

@[simp]
lemma chartRSTwistInv_apply
    (α b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E)
    (α' : Tensor0SModel r ℝ E) :
    chartRSTwistInv (I := I) (M := M) α b r s T α' =
      (T (α'.compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α
              b))).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b) := by
  rfl

lemma chartRSTwistInv_eq_congrLinearEquiv_symm
    (α b : M) (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    chartRSTwistInv (I := I) (M := M) α b r s T =
      (TensorRSModel.congrLinearEquiv
        (chartTransitionLinearEquiv (I := I) (M := M) α hb) r s).symm T := by
  refine ContinuousLinearMap.ext ?_
  intro α'
  rw [chartRSTwistInv_apply]
  have hL : ((chartTransitionLinearEquiv (I := I) (M := M) α hb : E ≃L[ℝ] E) :
      E →L[ℝ] E) = chartTrivializationLinearMap (I := I) (M := M) α b := by
    ext v
    rfl
  have hL' : (((chartTransitionLinearEquiv (I := I) (M := M) α hb).symm : E ≃L[ℝ] E) :
      E →L[ℝ] E) = chartTrivializationLinearMapSymm (I := I) (M := M) α b := by
    ext v
    rfl
  rw [TensorRSModel.congrLinearEquiv]
  rw [ContinuousLinearEquiv.arrowCongr_symm]
  rw [ContinuousLinearEquiv.arrowCongr_apply]
  simp only [ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_symm,
    ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_apply,
    ContinuousLinearEquiv.symm_symm, hL, hL']

lemma chartRSTwistInv_chartRSTwist
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    chartRSTwistInv (I := I) (M := M) α b r s
        (chartRSTwist (I := I) (M := M) α b r s T) = T := by
  rw [chartRSTwistInv_eq_congrLinearEquiv_symm (I := I) (M := M) α b hb r s,
    chartRSTwist_eq_congrLinearEquiv (I := I) (M := M) α b hb r s]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

lemma chartRSTwist_chartRSTwistInv
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    chartRSTwist (I := I) (M := M) α b r s
        (chartRSTwistInv (I := I) (M := M) α b r s T) = T := by
  rw [chartRSTwist_eq_congrLinearEquiv (I := I) (M := M) α b hb r s,
    chartRSTwistInv_eq_congrLinearEquiv_symm (I := I) (M := M) α b hb r s]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

lemma chartRSTwist_injective
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) :
    Function.Injective
      (chartRSTwist (I := I) (M := M) α b r s) := by
  intro T₀ T₁ h
  rw [chartRSTwist_eq_congrLinearEquiv (I := I) (M := M) α b hb r s] at h
  exact (TensorRSModel.congrLinearEquiv
    (chartTransitionLinearEquiv (I := I) (M := M) α hb) r s).injective h

lemma chartRSTwist_ne_zero
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) {T : TensorRSModel r s ℝ E} (hT : T ≠ 0) :
    chartRSTwist (I := I) (M := M) α b r s T ≠ 0 := by
  intro hzero
  have hzero' : TensorRSModel.congrLinearEquiv
      (chartTransitionLinearEquiv (I := I) (M := M) α hb) r s T = 0 := by
    rw [← chartRSTwist_eq_congrLinearEquiv (I := I) (M := M) α b hb r s]
    exact hzero
  exact hT ((TensorRSModel.congrLinearEquiv
    (chartTransitionLinearEquiv (I := I) (M := M) α hb) r s).injective (by
      simpa using hzero'))

end TwistInvertible

section Positivity

lemma chartTensorInnerPointwise_rs_model_pos_of_ne_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {T : TensorRSModel r s ℝ E} (hT : T ≠ 0) :
    0 < chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T := by
  classical
  rw [chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
      (I := I) (M := M) g r s α hb T T]
  have hTwist_ne : chartRSTwist (I := I) (M := M) α b r s T ≠ 0 :=
    chartRSTwist_ne_zero (I := I) (M := M) α hb r s hT
  set Q : ℝ :=
    tensorInnerPointwise (I := I) (M := M) g r s b
      (chartRSTwist (I := I) (M := M) α b r s T)
      (chartRSTwist (I := I) (M := M) α b r s T)
  have hQ_nn : 0 ≤ Q :=
    tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have := (tensorInnerPointwise_eq_zero_iff (I := I) (M := M) g r s b
      (chartRSTwist (I := I) (M := M) α b r s T)).mp hQ0
    exact hTwist_ne this
  exact lt_of_le_of_ne hQ_nn (Ne.symm hQ_ne)

end Positivity

section Compactness

variable [CompactSpace M]

lemma pouTsupport_isCompact
    [T2Space M] [SigmaCompactSpace M] (α : M) :
    IsCompact (tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
  (isClosed_tsupport _).isCompact

omit [CompactSpace M] in
lemma pouTsupport_subset_baseSet
    [T2Space M] [SigmaCompactSpace M] (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      (trivializationAt E (TangentSpace I) α).baseSet := by
  intro x hx
  rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source]
  exact (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) α hx

end Compactness

noncomputable def chartTensorInnerPointwiseRsModelForm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M) :
    TensorRSModel r s ℝ E →ₗ[ℝ] TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun T U => chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T U)
    (fun T T' U => chartTensorInnerPointwise_rs_model_add_left
      (I := I) (M := M) g r s α b T T' U)
    (fun c T U => chartTensorInnerPointwise_rs_model_smul_left
      (I := I) (M := M) g r s α b c T U)
    (fun T U U' => chartTensorInnerPointwise_rs_model_add_right
      (I := I) (M := M) g r s α b T U U')
    (fun c T U => chartTensorInnerPointwise_rs_model_smul_right
      (I := I) (M := M) g r s α b c T U)

@[simp]
lemma chartTensorInnerPointwiseRsModelForm_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T U : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModelForm (I := I) (M := M) g r s α b T U =
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T U := rfl

section LowerBound

variable [NeZero (Module.finrank ℝ E)]
variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartTensorInnerPointwise_rs_model_lower_bound_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K_M : Set M} (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b : M, b ∈ K_M →
        ∀ T : TensorRSModel r s ℝ E, ‖T‖ = 1 →
          ε ≤ chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b T T := by
  classical
  let Q : M → TensorRSModel r s ℝ E →ₗ[ℝ] TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
    fun b => chartTensorInnerPointwiseRsModelForm (I := I) (M := M) g r s α b
  have hQ : ContinuousOn (fun p : M × TensorRSModel r s ℝ E => Q p.1 p.2 p.2)
      (K_M ×ˢ (Set.univ : Set (TensorRSModel r s ℝ E))) := by
    refine (chartTensorInnerPointwise_rs_model_quadratic_continuousOn
      (I := I) (M := M) g r s α).mono ?_
    intro p hp
    exact ⟨hK_M_sub_baseSet hp.1, Set.mem_univ _⟩
  have hpos : ∀ b ∈ K_M, ∀ T : TensorRSModel r s ℝ E, T ≠ 0 → 0 < Q b T T := by
    intro b hb T hT
    exact chartTensorInnerPointwise_rs_model_pos_of_ne_zero
      (I := I) (M := M) g r s α (hK_M_sub_baseSet hb) hT
  obtain ⟨ε, _C, hε, _hC, hbounds⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_quadratic_form_bounds_of_compact
      (X := M) (V := TensorRSModel r s ℝ E) (K := K_M) hK_M_compact hQ hpos
  refine ⟨ε, hε, ?_⟩
  intro b hb T hT
  simpa [Q, hT] using (hbounds b hb T).1

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartTensorInnerPointwise_rs_model_lower_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E, ‖T‖ = 1 →
          ε ≤ chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b T T :=
  exists_chartTensorInnerPointwise_rs_model_lower_bound_on_compact
    (I := I) (M := M) g r s α
    (pouTsupport_isCompact (I := I) (M := M) α)
    (pouTsupport_subset_baseSet (I := I) (M := M) α)

end LowerBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
