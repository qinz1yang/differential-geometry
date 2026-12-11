module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CometricTraceSelf
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Coefficient

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def pccJetC (i : ℕ) : ℝ :=
  operatorFieldApplicationGdiag (E := E) i * (Module.finrank ℝ E : ℝ) ^ 8

def ricciJetC (i : ℕ) : ℝ := (10 / 4 : ℝ) * pccJetC (E := E) i

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem pccJetC_nonneg (i : ℕ) : 0 ≤ pccJetC (E := E) i := by
  exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i) (by positivity)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem ricciJetC_nonneg (i : ℕ) : 0 ≤ ricciJetC (E := E) i := by
  exact mul_nonneg (by norm_num) (pccJetC_nonneg (E := E) i)

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem pcc_riemannianFiberNormSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)).toSection x) ≤
      pccJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
  have h := Intrinsic.DeTurck.PrincipalCometric.pcc_riemannianFiberNormSq_of_bound (I := I) (M := M) g₀ g₁
    (K := (Module.finrank ℝ E : ℝ) ^ 6) (by positivity)
    (fun b => cometricTrace_riemannianFiberNormSq (I := I) (M := M) g₀ b) i x
  convert h using 1
  simp only [pccJetC]
  ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem ricci_riemannianFiberNormSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
            - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)).toSection x) ≤
      ricciJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
  refine (Intrinsic.DeTurck.PrincipalCometric.riemannianFiberNormSq_iteratedCovGrad_ricciDeTurckPrincipalCoefficient_sub_le (I := I) (M := M) g₀ g₁ i x).trans ?_
  calc
    _ ≤ (10 / 4 : ℝ) * (pccJetC (E := E) i *
          ∑ j ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x)) :=
      mul_le_mul_of_nonneg_left (pcc_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i x) (by norm_num)
    _ = ricciJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
      simp only [ricciJetC]
      ring

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem traceCoeff_sub_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    traceHessianCoeff (I := I) (M := M) g₀ g₁ -
        traceHessianCoeff (I := I) (M := M) g₀ g₀ =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
        traceHessianSlotPerm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    traceHessianCoeff_toSection, traceHessianCoeff_toSection,
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [sub_apply, DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply,
    Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff_eq_cometricDoubleTrace_sub,
    sub_apply, traceHessianFib, traceHessianFib,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    domDomCongrFib_apply]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem trace_riemannianFiberNormSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (traceHessianCoeff (I := I) (M := M) g₀ g₁ -
            traceHessianCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤
      pccJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
  rw [traceCoeff_sub_eq (I := I) (M := M) g₀ g₁,
    DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2
      (Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
      traceHessianSlotPerm i x]
  exact pcc_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem jetL2_of_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) (A : SmoothCcTensor g 4 2)
    (B : SmoothCcTensor g 2 2) (C : ℝ) (i : ℕ)
    (h : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i A).toSection x) ≤
        C * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j B).toSection x)) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i A‖ ^ 2 ≤
      C * ∑ j ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j B‖ ^ 2 := by
  have hF_int : MeasureTheory.Integrable
      (fun x => C * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j B).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (MeasureTheory.integrable_finsetSum (Finset.range (i + 1))
      (fun j _ => Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g 2 (2 + j)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j B))).const_mul C
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 4 (2 + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i A)
    (fun x => C * ∑ j ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j B).toSection x)) hF_int h
  refine le_trans key (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum (Finset.range (i + 1))
    (fun j _ => Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g 2 (2 + j)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j B))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [SmoothCcTensor.norm_def (I := I) (M := M)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j B)]
  exact (Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
    (I := I) (M := M) g 2 (2 + j)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j B)).symm

omit [I.Boundaryless] in
theorem pcc_l2_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
      pccJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
  jetL2_of_riemannianFiberNormSq (I := I) (M := M) g₀
    (Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁) (pccJetC (E := E) i) i
    (pcc_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i)

omit [I.Boundaryless] in
theorem ricci_l2_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁ -
          Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
      ricciJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
  jetL2_of_riemannianFiberNormSq (I := I) (M := M) g₀
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁ -
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)
    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁) (ricciJetC (E := E) i) i
    (ricci_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i)

omit [I.Boundaryless] in
theorem trace_l2_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (traceHessianCoeff (I := I) (M := M) g₀ g₁ -
          traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
      pccJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
  jetL2_of_riemannianFiberNormSq (I := I) (M := M) g₀
    (traceHessianCoeff (I := I) (M := M) g₀ g₁ -
      traceHessianCoeff (I := I) (M := M) g₀ g₀)
    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁) (pccJetC (E := E) i) i
    (trace_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i)

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Coefficient

end
