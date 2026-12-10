module

public import DifferentialGeometry.Analysis.Sobolev.AntidiagonalTupleProductGrid
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RecoveryEndomorphismJetBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.ParallelRaise
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.TensorRaise
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Basic
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

open DifferentialGeometry.Geometry.Connection.OperatorField
open DifferentialGeometry.Analysis.Calculus.CovariantDerivative.BilinearLeibniz

@[expose] public section


open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg riemannianFiberNormSq_sum_le_card_mul)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Metric.Perturbation (metricCauchySchwarzBound)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev (ccTensorBilinSymm ccTensorBilinSymm_symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def metricComparisonEndomorphismField (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun := fun x : M => metricComparisonEndomorphism (I := I) g₀ g₁ x
  contMDiff_toFun := by
    apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
      (F₂ := E) (V₂ := fun z : M => TangentSpace I z)
      (φ := fun x => metricComparisonEndomorphism (I := I) g₀ g₁ x)
    intro Y
    have hsharpY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
          (DifferentialGeometry.Geometry.Metric.metricSharp
            (I := I) g₁ b (g₀.inner b (Y b)).toLinearMap)) := by
      apply metricSharp_contMDiff_total (I := I) g₁
      intro γ j
      exact metricFlat_chartComponent_contMDiffOn (I := I) g₀ Y γ j
    refine hsharpY.congr (fun x => ?_)
    rw [metricComparisonEndomorphism_apply, DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM_eq_metricSharp]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] lemma metricComparisonEndomorphismField_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ x) =
      metricComparisonEndomorphism (I := I) g₀ g₁ x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_neg_fib (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (-v) =
      riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (-v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_neg]
  rw [← neg_one_smul ℝ (TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r)
        (s := s) (x := x) v)]
  rw [tensorInnerPointwise_smul_left, tensorInnerPointwise_smul_right]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotExtendFib_comp (p q r : ℕ) (x : M)
    (A : Tensor0SSpace p I x →L[ℝ] Tensor0SSpace q I x)
    (B : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace p I x) :
    (Defs.Spectral.slotExtendPointwise (I := I) (M := M) p q x A).comp
        (Defs.Spectral.slotExtendPointwise (I := I) (M := M) r p x B) =
      Defs.Spectral.slotExtendPointwise (I := I) (M := M) r q x (A.comp B) := by
  apply ContinuousLinearMap.ext
  intro D
  rw [ContinuousLinearMap.comp_apply]
  rw [Defs.Spectral.slotExtendFib_apply, Defs.Spectral.slotExtendFib_apply, Defs.Spectral.slotExtendFib_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.comp_assoc]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotExtendFib_id_eq (r : ℕ) (x : M) :
    Defs.Spectral.slotExtendPointwise (I := I) (M := M) r r x
        (ContinuousLinearMap.id ℝ (Tensor0SSpace r I x)) =
      ContinuousLinearMap.id ℝ (Tensor0SSpace (r + 1) I x) := by
  apply ContinuousLinearMap.ext
  intro D
  rw [Defs.Spectral.slotExtendFib_apply, ContinuousLinearMap.id_comp,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma operatorFieldApplicationLeibnizPsi_diag_eq (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) (i : ℕ) :
    operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i =
      Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g b c i Φ := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hss : operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (i + 1) =
          (if i + 1 < i + 1 then
              CovariantGradient.covGrad (I := I) (M := M) g (b + (i + 1)) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (i + 1))
            else 0) +
            castCcTensorSourceRank g (c + (i + 1)) (by omega : (b + i) + 1 = b + (i + 1))
              (castCcTensorRank g ((b + i) + 1) (by omega : (c + i) + 1 = c + (i + 1))
                (Defs.Spectral.slotExtend (I := I) (M := M) g (b + i) (c + i)
                  (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i))) := rfl
      rw [hss, ite_eq_right (by omega : ¬ i + 1 < i + 1), zero_add]
      rw [show castCcTensorSourceRank g (c + (i + 1)) (by omega : (b + i) + 1 = b + (i + 1))
            (castCcTensorRank g ((b + i) + 1) (by omega : (c + i) + 1 = c + (i + 1))
              (Defs.Spectral.slotExtend (I := I) (M := M) g (b + i) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i))) =
          Defs.Spectral.slotExtend (I := I) (M := M) g (b + i) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i i) from by
        rw [castCcTensorRank, castCcTensorSourceRank]]
      rw [show Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g b c (i + 1) Φ =
            Defs.Spectral.slotExtend (I := I) (M := M) g (b + i) (c + i)
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g b c i Φ) from rfl, ih]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma riemannianFiberNormSq_iteratedCovGrad_exp_congr (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) {e₁ e₂ : ℕ} (h : e₁ = e₂) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + e₁) x
        ((CovariantGradient.iteratedCovGrad (I := I) g r s e₁ Φ).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + e₂) x
        ((CovariantGradient.iteratedCovGrad (I := I) g r s e₂ Φ).toSection x) := by
  subst h; rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_le
    (g : SmoothRiemannianMetric I M) (b c : ℕ) (Φ : SmoothCcTensor g b c) (x : M) :
    ∀ i k p d : ℕ, k + d = i →
      riemannianFiberNormSq (I := I) (M := M) g (b + k) ((c + i) + p) x
          ((CovariantGradient.iteratedCovGrad (I := I) g (b + k) (c + i) p
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i k)).toSection x) ≤
        (4 : ℝ) ^ i * (Module.finrank ℝ E : ℝ) ^ k *
          riemannianFiberNormSq (I := I) (M := M) g b (c + (p + d)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g b c (p + d) Φ).toSection x) := by
  have hmul (i j : ℕ) (n v : ℝ) :
      n * ((4 : ℝ) ^ i * n ^ j * v) = (4 : ℝ) ^ i * n ^ (j + 1) * v := by
    rw [pow_succ]
    ring
  have hfour (i : ℕ) (n v : ℝ) :
      (4 : ℝ) ^ (i + 1) * n * v = 4 * ((4 : ℝ) ^ i * n * v) := by
    rw [pow_succ]
    ring
  intro i
  induction i with
  | zero =>
    intro k p d hkd
    obtain rfl : k = 0 := by omega
    obtain rfl : d = 0 := by omega
    have happ : operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ 0 0 = Φ := rfl
    rw [happ]
    simp only [pow_zero, one_mul]
    exact le_of_eq rfl
  | succ i ih =>
    intro k p d hkd
    match k, hkd with
    | 0, hkd =>
      obtain rfl : d = i + 1 := by omega
      have h0 : operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) 0 =
          CovariantGradient.covGrad (I := I) (M := M) g (b + 0) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i 0) := rfl
      rw [h0]
      erw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M)
        g (b + 0) (c + i) p
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i 0) x]
      have hih := ih 0 (p + 1) i (by omega)
      rw [riemannianFiberNormSq_iteratedCovGrad_exp_congr (I := I) (M := M) g b c Φ x
        (show (p + 1) + i = p + (i + 1) by omega)] at hih
      refine le_trans hih ?_
      refine mul_le_mul_of_nonneg_right ?_
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g b (c + (p + (i + 1))) x _)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    | (j + 1), hkd =>
      have hjd : j + d = i := by omega
      have hrec : operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ (i + 1) (j + 1) =
          (if j + 1 < i + 1 then
              CovariantGradient.covGrad (I := I) (M := M) g (b + (j + 1)) (c + i)
                (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1))
            else 0) +
            Defs.Spectral.slotExtend (I := I) (M := M) g (b + j) (c + i)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i j) := rfl
      rw [hrec]
      by_cases hji : j < i
      · rw [ite_eq_left (by omega : j + 1 < i + 1)]
        rw [iteratedCovGrad_add, SmoothCcTensor.toSection_add]
        refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g (b + (j + 1))
          ((c + (i + 1)) + p) x _ _) ?_
        obtain ⟨e, he⟩ : ∃ e, (j + 1) + e = i := ⟨i - (j + 1), by omega⟩
        have bA : riemannianFiberNormSq (I := I) (M := M) g (b + (j + 1)) ((c + (i + 1)) + p) x
              ((CovariantGradient.iteratedCovGrad (I := I) g (b + (j + 1)) (c + (i + 1)) p
                (CovariantGradient.covGrad (I := I) (M := M) g (b + (j + 1)) (c + i)
                  (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1)))).toSection x) ≤
            (4 : ℝ) ^ i * (Module.finrank ℝ E : ℝ) ^ (j + 1) *
              riemannianFiberNormSq (I := I) (M := M) g b (c + (p + d)) x
                ((CovariantGradient.iteratedCovGrad (I := I) g b c (p + d) Φ).toSection x) := by
          erw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M)
            g (b + (j + 1)) (c + i) p
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i (j + 1)) x]
          have hihA := ih (j + 1) (p + 1) e he
          rw [riemannianFiberNormSq_iteratedCovGrad_exp_congr (I := I) (M := M) g b c Φ x
            (show (p + 1) + e = p + d by omega)] at hihA
          exact hihA
        have bB : riemannianFiberNormSq (I := I) (M := M) g (b + (j + 1)) ((c + (i + 1)) + p) x
              ((CovariantGradient.iteratedCovGrad (I := I) g (b + (j + 1)) (c + (i + 1)) p
                (Defs.Spectral.slotExtend (I := I) (M := M) g (b + j) (c + i)
                  (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i j))).toSection x) ≤
            (4 : ℝ) ^ i * (Module.finrank ℝ E : ℝ) ^ (j + 1) *
              riemannianFiberNormSq (I := I) (M := M) g b (c + (p + d)) x
                ((CovariantGradient.iteratedCovGrad (I := I) g b c (p + d) Φ).toSection x) := by
          refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
            (I := I) (M := M) g (b + j) (c + i)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i j) p x) ?_
          refine le_trans (mul_le_mul_of_nonneg_left (ih j p d hjd) (by positivity))
            (le_of_eq ?_)
          exact hmul i j _ _
        rw [hfour]
        linarith only [bA, bB]
      · have hji' : ¬ (j + 1 < i + 1) := by omega
        rw [ite_eq_right hji', zero_add]
        refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
          (I := I) (M := M) g (b + j) (c + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ i j) p x) ?_
        refine le_trans (mul_le_mul_of_nonneg_left (ih j p d hjd) (by positivity)) ?_
        rw [hmul]
        refine mul_le_mul_of_nonneg_right ?_
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g b (c + (p + d)) x _)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma metricComparisonEndomorphism_self (g₀ : SmoothRiemannianMetric I M) (x : M) :
    metricComparisonEndomorphism (I := I) g₀ g₀ x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [metricComparisonEndomorphism_apply, DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM, ContinuousLinearMap.id_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem metricComparisonEndomorphismField_inner_eq
    (g gm : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    gm.inner x (metricComparisonEndomorphismField (I := I) (M := M) g gm x v) w =
      g.inner x v w := by
  rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_apply]
  rw [inverseMetricSharpFib_inner (I := I) gm x
    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x v) w]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x)
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x v) w =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x)
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x v) w from rfl]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem sharpFlatEndoCc_eq_endoSlotZeroCcTensor
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁ =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
        (metricComparisonEndomorphism (I := I) g₀ g₁ x) om from rfl]
  rw [Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M) x
    (metricComparisonEndomorphism (I := I) g₀ g₁ x) om w]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁).toSection x) om =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x om) from rfl]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om (metricComparisonEndomorphism (I := I) g₀ g₁ x w) =
      g₁.inner x (inverseMetricSharpFib (I := I) g₁ x om)
        (metricComparisonEndomorphism (I := I) g₀ g₁ x w) from by
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
    exact (inverseMetricSharpFib_inner (I := I) g₁ x om
      (metricComparisonEndomorphism (I := I) g₀ g₁ x w)).symm]
  rw [show metricComparisonEndomorphism (I := I) g₀ g₁ x w =
      inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w) from by
    rw [metricComparisonEndomorphism_apply]]
  rw [g₁.symm x (inverseMetricSharpFib (I := I) g₁ x om)
    (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w))]
  rw [inverseMetricSharpFib_inner (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w)
    (inverseMetricSharpFib (I := I) g₁ x om)]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  rw [g₀.symm x w (inverseMetricSharpFib (I := I) g₁ x om)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fullRaisedEndo_comp_recovery (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (metricComparisonEndomorphism (I := I) g₀ g₁ x).comp (metricComparisonEndomorphism (I := I) g₁ g₀ x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    metricComparisonEndomorphism_apply, metricComparisonEndomorphism_apply]
  rw [DifferentialGeometry.Geometry.Metric.g0FlatCLM_inverseMetricSharpFib (I := I) g₀ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x v)]
  rw [DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM (I := I) g₁ x v]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma recovery_comp_fullRaisedEndo (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (metricComparisonEndomorphism (I := I) g₁ g₀ x).comp (metricComparisonEndomorphism (I := I) g₀ g₁ x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    metricComparisonEndomorphism_apply, metricComparisonEndomorphism_apply]
  rw [DifferentialGeometry.Geometry.Metric.g0FlatCLM_inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x v)]
  rw [DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM (I := I) g₀ x v]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma operatorFieldComposition_recovery_eq (g₀ g₁ : SmoothRiemannianMetric I M) :
    ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))
          =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [operatorFieldComposition_toSection]
  simp only [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection, metricComparisonEndomorphismField_apply]
  rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_comp, fullRaisedEndo_comp_recovery, metricComparisonEndomorphism_self]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
lemma endoCovariantDerivative_fullRaised_self_eq_zero (g₀ : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x v) (Y x) = 0 := by
  have hLeib := Tensor.CovGrad.OperatorField.Calculus.endoCovariantDerivative_apply (I := I) (M := M) g₀
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) Y x v
  have hΛapp : (fun y : M => (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ y) (Y y)) =
      (fun y : M => Y y) := by
    funext y
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_self, ContinuousLinearMap.id_apply]
  rw [hLeib, hΛapp]
  rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_self, ContinuousLinearMap.id_apply]
  rw [sub_self]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma covGrad_slotInsert_self_eq_zero (g₀ : SmoothRiemannianMetric I M) :
    CovariantGradient.covGrad (I := I) (M := M) g₀ 1 1
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g₀ 1 1
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) x D m]
  rw [Tensor.CovGrad.OperatorField.Calculus.tensorCovDerivAt_slotInsertEndoCc_eq (I := I) (M := M) g₀ 0
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x (m 0)]
  rw [show ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))) =
      (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from by
    apply ContinuousLinearMap.ext
    intro w
    rw [zero_apply]
    obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I)
      (F := E) (V := fun y : M => TangentSpace I y) (n := (⊤ : ℕ∞)) x w
    rw [← hY]
    exact endoCovariantDerivative_fullRaised_self_eq_zero (I := I) (M := M) g₀ Y x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))]
  rw [show SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (0 + 1) 0 x
        (0 : TangentSpace I x →L[ℝ] TangentSpace I x) = 0 from by
    rw [show (0 : TangentSpace I x →L[ℝ] TangentSpace I x) =
        (0 : ℝ) • (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from (zero_smul ℝ _).symm,
      slotInsertEndoFib_smul_left, zero_smul]]
  simp [SmoothCcTensor.toSection_zero]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma iteratedCovGrad_slotInsert_self_eq_zero (g₀ : SmoothRiemannianMetric I M) (m : ℕ) :
    CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 :=
  Tensor.CovGrad.ConnectionDifference.RaisedKoszul.iteratedCovGrad_eq_zero_of_covGrad_eq_zero (I := I) (M := M) g₀ 1 1
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))
    (covGrad_slotInsert_self_eq_zero (I := I) (M := M) g₀) m

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma slotInsertEndoCc_raisedEndoField_comp_swap_eq_id (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x).comp
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)).toSection x) =
      ContinuousLinearMap.id ℝ (Tensor0SSpace 1 I x) := by
  simp only [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection, metricComparisonEndomorphismField_apply]
  rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_comp, recovery_comp_fullRaisedEndo]
  exact Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_id (I := I) (M := M) 0 x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma slotInsertIter_recovery_comp_eq_id (g₀ g₁ : SmoothRiemannianMetric I M)
    (w : ℕ) (x : M) :
    (show Tensor0SSpace (1 + w) I x →L[ℝ] Tensor0SSpace (1 + w) I x from
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 1 1 w
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x).comp
      (show Tensor0SSpace (1 + w) I x →L[ℝ] Tensor0SSpace (1 + w) I x from
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 1 1 w
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) =
      ContinuousLinearMap.id ℝ (Tensor0SSpace (1 + w) I x) := by
  induction w with
  | zero =>
      exact slotInsertEndoCc_raisedEndoField_comp_swap_eq_id (I := I) (M := M) g₀ g₁ x
  | succ w ih =>
      rw [show Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 1 1 (w + 1)
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) =
          Defs.Spectral.slotExtend (I := I) (M := M) g₀ (1 + w) (1 + w)
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 1 1 w
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))) from rfl]
      rw [show Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 1 1 (w + 1)
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) =
          Defs.Spectral.slotExtend (I := I) (M := M) g₀ (1 + w) (1 + w)
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 1 1 w
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))) from rfl]
      rw [Defs.Spectral.slotExtend_toSection, Defs.Spectral.slotExtend_toSection, slotExtendFib_comp, ih]
      exact slotExtendFib_id_eq (I := I) (M := M) (1 + w) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma master_isolation' (g₀ g₁ : SmoothRiemannianMetric I M) (w : ℕ)
    (X : SmoothCcTensor g₀ 1 (1 + w)) :
    ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + w) (1 + w)
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 1 1 w
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + w) (1 + w)
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 1 1 w
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))) X) = X := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [operatorFieldComposition_toSection, operatorFieldComposition_toSection]
  rw [← ContinuousLinearMap.comp_assoc]
  rw [slotInsertIter_recovery_comp_eq_id (I := I) (M := M) g₀ g₁ w x]
  rw [ContinuousLinearMap.id_comp]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma slotInsertEndoCc_add_local (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s (A + B) =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s A +
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s B := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s A +
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s B).toSection x) =
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s A).toSection x +
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s B).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [add_apply]
  simp only [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection]
  rw [show ((A + B) x) = A x + B x from by rw [ContMDiffSection.coe_add]; rfl]
  rw [slotInsertEndoFib_add_left, add_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
private lemma metricComparisonEndomorphismField_recovery_decomp (g₀ g₁ : SmoothRiemannianMetric I M) :
    metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ =
      metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀ +
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ := by
  apply ContMDiffSection.ext
  intro x
  rw [show ((metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀ +
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x) =
      metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀ x +
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x from by
    rw [ContMDiffSection.coe_add]; rfl]
  apply ContinuousLinearMap.ext
  intro v
  rw [metricComparisonEndomorphismField_apply, add_apply]
  rw [show (metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀ x) = DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x
    from rfl]
  rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_self, ContinuousLinearMap.id_apply]
  rw [metricComparisonEndomorphism_eq_diff_add_id]

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction (smoothCcTensorBilinForm ccTensorModel ccTensorBilin_apply) in
open DifferentialGeometry.Geometry.TensorField.Mixed (ccTensorMultilinear) in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_ccTensorBilin_local (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S b
        ![tangentSpaceModelContinuousLinearEquiv (I := I) b u,
          tangentSpaceModelContinuousLinearEquiv (I := I) b w] =
      smoothCcTensorBilinForm (I := I) g₀ S b u w := by
  rw [ccTensorBilin_apply (I := I) g₀ S b u w, ccTensorModel]
  rw [show ccTensorMultilinear (I := I) g₀ S b =
      (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from S.toSection b)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) b) from rfl]
  rw [Tensor.CovGrad.UnitModel.unitModel]
  refine congrArg _ ?_
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma cotangentToDual_cometricRaiseSlot0_eq (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (om : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w =
      ccTensorBilinSymm (I := I) g₀ T x (inverseMetricSharpFib (I := I) g₀ x om) w := by
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  rw [Tensor.cometricRaiseSlot0Field_toSection]
  rw [Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
  rw [show (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w) : ℝ) =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) from
    (Tensor0SSpace.toModel_apply_tangent _ _).symm]
  rw [interiorProduct_toModel_eval_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) (0 + 1) x
    (inverseMetricSharpFib (I := I) g₀ x om)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
        (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w)]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
            (ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
        (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₀ x om))
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (ccTensor02Symm (I := I) (M := M) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₀ x om),
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] from by
    rw [Tensor.CovGrad.UnitModel.unitModel]
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero, Matrix.cons_val_zero]
    · simp only [Fin.cons_succ]
      fin_cases j
      rfl]
  rw [unitModel_eq_ccTensorBilin_local, smoothCcTensorBilinForm_ccTensor02Symm]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma slotInsertEndoCc_gInvDiffRaised_eq_cometricRaise
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀) =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (ccTensor02Symm (I := I) (M := M) g₀ T) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [cotangentToDual_cometricRaiseSlot0_eq (I := I) (M := M) g₀ T x om w]
  simp only [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection]
  rw [show (metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀ x) =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x from rfl]
  rw [Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M) x
    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x) om w]
  rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, ← inverseMetricSharpFib_inner]
  rw [g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om)
    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x w)]
  rw [DifferentialGeometry.Geometry.Metric.inner_g1_metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x w
    (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [htie x w (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [add_sub_cancel_left]
  rw [ccTensorBilinSymm_symm (I := I) g₀ T x w (inverseMetricSharpFib (I := I) g₀ x om)]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma slotInsert_recovery_decomp
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀) =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) +
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (ccTensor02Symm (I := I) (M := M) g₀ T) := by
  rw [metricComparisonEndomorphismField_recovery_decomp (I := I) (M := M) g₀ g₁]
  rw [slotInsertEndoCc_add_local]
  rw [slotInsertEndoCc_gInvDiffRaised_eq_cometricRaise (I := I) (M := M) g₀ g₁ T htie]
  exact add_comm _ _

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_iteratedCovGrad_SI_M_succ_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (j + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (j + 1) T).toSection x) := by
  rw [slotInsert_recovery_decomp (I := I) (M := M) g₀ g₁ T htie, iteratedCovGrad_add]
  rw [show ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) +
        CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
          (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x +
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (j + 1)
          (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [iteratedCovGrad_slotInsert_self_eq_zero (I := I) (M := M) g₀ j]
  rw [show ((0 : SmoothCcTensor g₀ 1 (1 + (j + 1))).toSection x) =
      (0 : TensorRSSpace 1 (1 + (j + 1)) I x) from by rw [SmoothCcTensor.toSection_zero]; rfl]
  rw [zero_add]
  refine le_trans (le_of_eq ?_)
    (riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T (j + 1) x)
  exact Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (E := E) (I := I) (M := M)
    g₀ 0
    (ccTensor02Symm (I := I) (M := M) g₀ T) (j + 1) x

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_operatorFieldApplicationLeibnizPsi_recovery_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (m : ℕ) (k : ℕ) (hk : k ≤ m) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ (1 + k) (1 + (m + 1)) x
        ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) (m + 1) k).toSection x) ≤
      4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x) := by
  have hkey := riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_le (I := I) (M := M) g₀ 1 1
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) x (m + 1) k 0 ((m + 1) - k) (by omega)
  refine le_trans (le_of_eq ?_) (le_trans hkey ?_)
  · rfl
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [riemannianFiberNormSq_iteratedCovGrad_exp_congr (I := I) (M := M) g₀ 1 1
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) x
      (show 0 + ((m + 1) - k) = (m - k) + 1 by omega)]
    exact riemannianFiberNormSq_iteratedCovGrad_SI_M_succ_le (I := I) (M := M) g₀ g₁ T htie (m - k) x

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_iteratedCovGrad_SI_F_leibniz_grid_bound
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (m : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ (m + 1) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + 0) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 0
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) *
        ((m + 1 : ℝ) * ∑ k ∈ Finset.range (m + 1),
          (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x)) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 k
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                  (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)) := by
  have hleib := iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g₀ 1 1 1
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))
      (m + 1)
  rw [operatorFieldComposition_recovery_eq (I := I) (M := M) g₀ g₁,
    iteratedCovGrad_slotInsert_self_eq_zero (I := I) (M := M) g₀ m,
    Finset.sum_range_succ,
    operatorFieldApplicationLeibnizPsi_diag_eq (I := I) (M := M) g₀ 1 1
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
      (m + 1)] at hleib
  set sigSum := ∑ k ∈ Finset.range (m + 1), ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + k)
    (1 + (m + 1))
    (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
      (m + 1) k)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 k
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))
    with hsigDef
  have hdiag : ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (m + 1)) (1 + (m + 1))
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 1 1 (m + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)))
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))) = -sigSum :=
    eq_neg_of_add_eq_zero_right hleib.symm
  have hmi := master_isolation' (I := I) (M := M) g₀ g₁ (m + 1)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))
  rw [hdiag] at hmi
  have hsigToSection : (sigSum.toSection x : TensorRSSpace 1 (1 + (m + 1)) I x) =
      ∑ k ∈ Finset.range (m + 1),
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + k) (1 + (m + 1))
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) (m + 1) k)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 k
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))).toSection x) := by
    rw [hsigDef, SmoothCcTensor.toSection_sum_apply]
  have hSigmaBound : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
        (sigSum.toSection x) ≤
      (m + 1 : ℝ) * ∑ k ∈ Finset.range (m + 1),
        (4 ^ (m + 1) * (Module.finrank ℝ E : ℝ) ^ k *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x)) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 k
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) := by
    rw [hsigToSection]
    refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
      (Finset.range (m + 1)) (fun k =>
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + k) (1 + (m + 1))
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 1
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)) (m + 1) k)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 k
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)))).toSection x)) ?_
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro k hk
    have hkm : k ≤ m := by rw [Finset.mem_range] at hk; omega
    rw [operatorFieldComposition_toSection]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 (1 + k)
      (1 + (m + 1)) x _ _) ?_
    apply mul_le_mul_of_nonneg_right
      (riemannianFiberNormSq_operatorFieldApplicationLeibnizPsi_recovery_le (I := I) (M := M) g₀ g₁ T htie m k hkm x)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + k) x _)
  rw [← hmi, operatorFieldComposition_toSection]
  refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 (1 + (m + 1))
    (1 + (m + 1)) x _ _) ?_
  rw [riemannianFiberNormSq_slotExtendIter_eq (I := I) (M := M) g₀ 1 1 (m + 1)
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) x]
  rw [show ((-sigSum).toSection x : TensorRSSpace 1 (1 + (m + 1)) I x) =
      -(sigSum.toSection x) from by rw [SmoothCcTensor.toSection_neg]; rfl]
  rw [riemannianFiberNormSq_neg_fib]
  exact mul_le_mul_of_nonneg_left hSigmaBound
    (mul_nonneg (by positivity)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + 0) x _))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma fiberNormSqComponent_slotInsertFULL
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 1 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) n e K J =
      g₀.inner x (e (K 0)) (metricComparisonEndomorphism (I := I) g₀ g₁ x (e (J 0))) := by
  have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) n e K J =
      Tensor0SSpace.toModel
        ((SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x (metricComparisonEndomorphism (I := I) g₀ g₁ x))
          (coframeS (I := I) (M := M) g₀ x 1 e K))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := by
    unfold fiberNormSqComponent coframeS
    rfl
  rw [hcomp]
  rw [Tensor0SSpace.toModel_apply_tangent, slotInsertEndoFib_apply_natural]
  rw [Tensor0SSpace.eval_eq, coframeS_apply, Fin.prod_univ_one, Function.update_self]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_slotInsertFULL_zero_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) ≤
      ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
  classical
  have hceil0 : 0 < 1 - δ₀ := sub_pos.mpr hδ₀
  have hcoeff : 0 < 1 - δ := sub_pos.mpr (hδ.trans_lt hδ₀)
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  have hg₁ : ∀ (b : M) (u₁ u₂ : TangentSpace I b),
      g₁.inner b u₁ u₂ = g₀.inner b u₁ u₂ + ccTensorBilinSymm (I := I) g₀ T b u₁ u₂ :=
    fun b u₁ u₂ => h b u₁ u₂
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 1 1 x
    ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) e bse hnE hbse horth]
  have hinv_le : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
    rw [div_le_div_iff₀ hcoeff hceil0]; simpa only [one_mul] using sub_le_sub_left hδ 1
  have heach : ∀ (K J : Fin 1 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) n e K J) ^ 2 ≤
        (1 / (1 - δ₀)) ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_slotInsertFULL (I := I) (M := M) g₀ g₁ x e K J]
    set u : TangentSpace I x := metricComparisonEndomorphism (I := I) g₀ g₁ x (e (J 0)) with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x (e (K 0)) u
    have hKK : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by rw [horth (K 0) (K 0)]; simp
    rw [hKK, one_mul] at hcs
    have hsfib := sqrt_inner_metricComparisonEndomorphism_le (I := I) g₀ g₁
      (ccTensorBilinSymm (I := I) g₀ T) hg₁ (hδ.trans_lt hδ₀) hδ0 hbound x (e (J 0))
    have hJJ : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    rw [hJJ, Real.sqrt_one, mul_one] at hsfib
    rw [← hu_def] at hsfib
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u :=
      Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have huu_le : g₀.inner x u u ≤ (1 / (1 - δ₀)) ^ 2 := by
      rw [← hsqrt_eq]
      have hsfib' : Real.sqrt (g₀.inner x u u) ≤ 1 / (1 - δ₀) := le_trans hsfib hinv_le
      exact pow_le_pow_left₀ hsqrt_nn hsfib' 2
    calc (g₀.inner x (e (K 0)) u) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (1 / (1 - δ₀)) ^ 2 := huu_le
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
          ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)).toSection x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n, (1 / (1 - δ₀)) ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 1 → Fin n) : ℝ) *
        (1 / (1 - δ₀)) ^ 2 := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
        simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
        rw [← hnE]
        ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma fiberNormSqComponent_slotInsertE
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 1 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) n e K J =
      g₀.inner x (e (K 0)) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x (e (J 0))) := by
  have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) n e K J =
      Tensor0SSpace.toModel
        ((SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x))
          (coframeS (I := I) (M := M) g₀ x 1 e K))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := by
    unfold fiberNormSqComponent coframeS
    rfl
  rw [hcomp]
  rw [Tensor0SSpace.toModel_apply_tangent, slotInsertEndoFib_apply_natural]
  rw [Tensor0SSpace.eval_eq, coframeS_apply, Fin.prod_univ_one, Function.update_self]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_slotInsertE_zero_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) ≤
      ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
  classical
  have hceil0 : 0 < 1 - δ₀ := sub_pos.mpr hδ₀
  have hcoeff : 0 < 1 - δ := sub_pos.mpr (hδ.trans_lt hδ₀)
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  have hg₁ : ∀ (b : M) (u₁ u₂ : TangentSpace I b),
      g₁.inner b u₁ u₂ = g₀.inner b u₁ u₂ + ccTensorBilinSymm (I := I) g₀ T b u₁ u₂ :=
    fun b u₁ u₂ => h b u₁ u₂
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 1 1 x
    ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) e bse hnE hbse horth]
  have hratio : δ / (1 - δ) ≤ 1 / (1 - δ₀) := by
    rw [div_le_div_iff₀ hcoeff hceil0]
    nlinarith only [mul_le_mul_of_nonneg_left hδ hδ0, sq_nonneg (1 - δ)]
  have heach : ∀ (K J : Fin 1 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) n e K J) ^ 2 ≤
        (1 / (1 - δ₀)) ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_slotInsertE (I := I) (M := M) g₀ g₁ x e K J]
    set u : TangentSpace I x := DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x (e (J 0)) with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x (e (K 0)) u
    have hKK : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by rw [horth (K 0) (K 0)]; simp
    rw [hKK, one_mul] at hcs
    have hsfib := DifferentialGeometry.Geometry.Metric.sqrt_inner_metricComparisonDifferenceEndomorphism_le (I := I) g₀ g₁
      (ccTensorBilinSymm (I := I) g₀ T) hg₁ (hδ.trans_lt hδ₀) hδ0 hbound x (e (J 0))
    have hJJ : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    rw [hJJ, Real.sqrt_one, mul_one] at hsfib
    rw [← hu_def] at hsfib
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u :=
      Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have huu_le : g₀.inner x u u ≤ (1 / (1 - δ₀)) ^ 2 := by
      rw [← hsqrt_eq]
      have hsfib' : Real.sqrt (g₀.inner x u u) ≤ 1 / (1 - δ₀) := le_trans hsfib hratio
      exact pow_le_pow_left₀ hsqrt_nn hsfib' 2
    calc (g₀.inner x (e (K 0)) u) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (1 / (1 - δ₀)) ^ 2 := huu_le
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
          ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n, (1 / (1 - δ₀)) ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 1 → Fin n) : ℝ) *
        (1 / (1 - δ₀)) ^ 2 := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
        simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
        rw [← hnE]
        ring

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem
    exists_metricComparisonEndomorphismField_jet_recursion
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (A : ℝ) (B : ℕ → ℝ), 0 ≤ A ∧ (∀ m, 0 ≤ B m) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (x : M),
        (riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 0
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤ A) ∧
        (∀ m : ℕ,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                  (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
            B m * ∑ k ∈ Finset.range (m + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + ((m - k) + 1)) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 ((m - k) + 1) T).toSection x) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 k
                    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)) := by
  have scalar_bound (d a : ℝ) (hd : 1 ≤ d) (ha : 0 ≤ a)
      (F G : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) (hG : ∀ j, 0 ≤ G j)
      (hbase : F 0 ≤ a) (m : ℕ) :
      d ^ (m + 1) * F 0 * ((m + 1 : ℝ) * ∑ k ∈ Finset.range (m + 1),
        (4 ^ (m + 1) * d ^ k * G ((m - k) + 1)) * F k) ≤
      d ^ (m + 1) * a * ((m : ℝ) + 1) * 4 ^ (m + 1) * d ^ m *
        ∑ k ∈ Finset.range (m + 1), G ((m - k) + 1) * F k := by
    have hd0 : 0 ≤ d := zero_le_one.trans hd
    have h4 : 0 ≤ (4 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
    have hm : 0 ≤ (m : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have hsum : (∑ k ∈ Finset.range (m + 1),
        (4 ^ (m + 1) * d ^ k * G ((m - k) + 1)) * F k) ≤
        (4 ^ (m + 1) * d ^ m) *
          ∑ k ∈ Finset.range (m + 1), G ((m - k) + 1) * F k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      calc
        (4 ^ (m + 1) * d ^ k * G ((m - k) + 1)) * F k ≤
            (4 ^ (m + 1) * d ^ m * G ((m - k) + 1)) * F k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hkm) h4) (hG _)) (hF _)
        _ = (4 ^ (m + 1) * d ^ m) * (G ((m - k) + 1) * F k) := mul_assoc _ _ _
    have hleft := mul_le_mul_of_nonneg_left hbase (pow_nonneg hd0 (m + 1))
    have hright := mul_le_mul_of_nonneg_left hsum hm
    have hsum0 : 0 ≤ (m + 1 : ℝ) * ∑ k ∈ Finset.range (m + 1),
        (4 ^ (m + 1) * d ^ k * G ((m - k) + 1)) * F k :=
      mul_nonneg hm (Finset.sum_nonneg (fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg h4 (pow_nonneg hd0 _)) (hG _)) (hF _)))
    calc
      _ ≤ (d ^ (m + 1) * a) * (((m : ℝ) + 1) * ((4 ^ (m + 1) * d ^ m) *
          ∑ k ∈ Finset.range (m + 1), G ((m - k) + 1) * F k)) :=
        mul_le_mul hleft hright hsum0 (mul_nonneg (pow_nonneg hd0 _) ha)
      _ = _ := by ring
  let d : ℝ := Module.finrank ℝ E
  let a : ℝ := d ^ 2 * (1 / (1 - δ₀)) ^ 2
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨a, fun m => d ^ (m + 1) * a * ((m : ℝ) + 1) * 4 ^ (m + 1) * d ^ m,
    ha, fun m => ?_, ?_⟩
  · exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg hd0 _) ha)
          (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (pow_nonneg (by norm_num) _))
      (pow_nonneg hd0 _)
  · intro g₀ g₁ T htie δ hδ_le hδ0 hbound x
    let F : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)
    let G : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)
    have hF : ∀ j, 0 ≤ F j := fun j =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + j) x _
    have hG : ∀ j, 0 ≤ G j := fun j =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
    have hbase : F 0 ≤ a := by
      dsimp only [F]
      rw [CovariantGradient.iteratedCovGrad_zero]
      exact riemannianFiberNormSq_slotInsertFULL_zero_le (I := I) (M := M) g₀
        hδ₀ g₁ T htie hδ_le hδ0 hbound x
    refine ⟨hbase, ?_⟩
    intro m
    exact (riemannianFiberNormSq_iteratedCovGrad_SI_F_leibniz_grid_bound
      (I := I) (M := M) g₀ g₁ T htie m x).trans
      (scalar_bound d a hd ha F G hF hG hbase m)

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem invDiff_zero_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨A, B, hA, hB, hrec⟩ :=
    exists_metricComparisonEndomorphismField_jet_recursion
      (I := I) (M := M) hδ₀
  refine ⟨fun i => (DifferentialGeometry.Analysis.Sobolev.antidiagonalTupleGridCoefficientSum A B i).1 +
      (Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2,
    fun i => add_nonneg (DifferentialGeometry.Analysis.Sobolev.antidiagonalTupleGridCoefficientSum_nonneg A B hA hB i).1
      (by positivity), ?_⟩
  intro g₀ g₁ T htie δ hδ_le hδ0 hbound i x
  obtain ⟨hbaseF, hstepF⟩ := hrec g₀ g₁ T htie hδ_le hδ0 hbound x
  have hD₀nn : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by positivity
  have hfullgrid := DifferentialGeometry.Analysis.Sobolev.antidiagonalTupleGrid_convolution_bound
    (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x))
    (fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _)
    (fun k => riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + k) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 k
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x))
    A hA B hB hbaseF hstepF
  have hfg : metricComparisonEndomorphismField (I := I) (M := M) g₁ g₁ =
      metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ := by
    apply ContMDiffSection.ext
    intro y
    apply ContinuousLinearMap.ext
    intro v
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_self,
      metricComparisonEndomorphism_self]
  have hid_eq : Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₁) =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
    rw [hfg]
  have hFULLeq : Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₁) := by
    rw [← slotInsertEndoCc_add_local]
    congr 1
    exact metricComparisonEndomorphismField_recovery_decomp (I := I) (M := M) g₁ g₀
  have hE0 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (1 / (1 - δ₀)) ^ 2 :=
    riemannianFiberNormSq_slotInsertE_zero_le (I := I) (M := M) g₀ hδ₀ g₁ T
      (fun y v w => htie y v w) hδ_le hδ0 hbound x
  rw [show (∑ n ∈ Finset.range (i + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x)) =
      Combinatorics.compositionGrid
        (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i from rfl]
  rcases i with _ | i'
  · rw [CovariantGradient.iteratedCovGrad_zero,
      DifferentialGeometry.Combinatorics.compositionGrid_zero, mul_one]
    refine le_trans hE0 ?_
    have hrc : 0 ≤ (DifferentialGeometry.Analysis.Sobolev.antidiagonalTupleGridCoefficientSum A B 0).1 :=
      (DifferentialGeometry.Analysis.Sobolev.antidiagonalTupleGridCoefficientSum_nonneg A B hA hB 0).1
    exact le_add_of_nonneg_left hrc
  · have hzero_id : CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (i' + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₁)) = 0 := by
      rw [hid_eq]
      exact iteratedCovGrad_slotInsert_self_eq_zero (I := I) (M := M) g₀ i'
    have hbridge : CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (i' + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) =
        CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (i' + 1)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) := by
      rw [hFULLeq, iteratedCovGrad_add, hzero_id, add_zero]
    rw [hbridge]
    refine le_trans (hfullgrid (i' + 1)) ?_
    refine mul_le_mul_of_nonneg_right ?_
      (DifferentialGeometry.Combinatorics.compositionGrid_nonneg
        (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x))
        (fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _) (i' + 1))
    exact le_add_of_nonneg_right hD₀nn

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ := invDiff_zero_uniform (I := I) (M := M) hδ₀
  exact ⟨C, hC, hbnd g₀⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem invDiff_slot_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ :=
    invDiff_zero_uniform (I := I) (M := M) hδ₀
  refine ⟨fun i => (Module.finrank ℝ E : ℝ) * C i,
    fun i => mul_nonneg (Nat.cast_nonneg _) (hC i), ?_⟩
  intro g₀ g₁ T htie δ hδ_le hδ0 hbound i x
  have h2862 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (E := E) (I := I) (M := M) g₀ 1
    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) i x
  rw [pow_one] at h2862
  refine le_trans h2862 ?_
  have hchild := hbnd g₀ g₁ T htie hδ_le hδ0 hbound i x
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hchild (Nat.cast_nonneg _)

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem exists_metricComparisonDifferenceEndomorphismField_slot_covariant_jet_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ := invDiff_slot_uniform (I := I) (M := M) hδ₀
  exact ⟨C, hC, hbnd g₀⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem invDiff_grid_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ := invDiff_slot_uniform (I := I) (M := M) hδ₀
  refine ⟨C, hC, fun g₀ g₁ T htie δ hδ_le hδ0 hbound i x => ?_⟩
  rw [Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (E := E) (I := I) g₀ g₁]
  exact hbnd g₀ g₁ T htie hδ_le hδ0 hbound i x

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_inverseMetricDifferenceSlotCoefficient_diagonalProductGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ y v w, g₁.inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) ≤
          C i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  obtain ⟨C, hC, hbnd⟩ := invDiff_grid_uniform (I := I) (M := M) hδ₀
  exact ⟨C, hC, hbnd g₀⟩

section MetricComparisonSlotInsertion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem metricComparisonSlotInsertion_eq
    (g gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) gm g) =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
          (metricComparisonEndomorphismField (I := I) (M := M) g g) +
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
          (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g P) := by
  have hdiff : SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g P =
      metricComparisonDifferenceEndomorphismField (I := I) gm g := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    apply (DifferentialGeometry.Geometry.Metric.metricFlatMap (I := I) g x).injective
    ext w
    rw [DifferentialGeometry.Geometry.Metric.metricFlatMap_apply, DifferentialGeometry.Geometry.Metric.metricFlatMap_apply]
    rw [SymmetricEndomorphism.symmRaiseEndo_apply, SymmetricEndomorphism.inner_symmRaiseEndo]
    rw [show metricComparisonDifferenceEndomorphismField (I := I) gm g x =
        DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) gm g x from rfl]
    rw [DifferentialGeometry.Geometry.Metric.inner_g1_metricComparisonDifferenceEndomorphism]
    rw [htie]
    ring
  have hdec : metricComparisonEndomorphismField (I := I) (M := M) gm g =
      metricComparisonDifferenceEndomorphismField (I := I) gm g +
        metricComparisonEndomorphismField (I := I) (M := M) g g := by
    apply ContMDiffSection.ext
    intro x
    rw [show ((metricComparisonDifferenceEndomorphismField (I := I) gm g +
          metricComparisonEndomorphismField (I := I) (M := M) g g) x) =
        metricComparisonDifferenceEndomorphismField (I := I) gm g x +
          metricComparisonEndomorphismField (I := I) (M := M) g g x from by
      rw [ContMDiffSection.coe_add]; rfl]
    apply ContinuousLinearMap.ext
    intro v
    rw [metricComparisonEndomorphismField_apply, add_apply]
    rw [show (metricComparisonDifferenceEndomorphismField (I := I) gm g x) = DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) gm g x
      from rfl]
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_self, ContinuousLinearMap.id_apply]
    rw [metricComparisonEndomorphism_eq_diff_add_id]
  have hfull : metricComparisonEndomorphismField (I := I) (M := M) gm g =
      metricComparisonEndomorphismField (I := I) (M := M) g g +
        SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g P := by
    rw [hdec, hdiff, add_comm]
  rw [hfull, Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_add]

end MetricComparisonSlotInsertion

end Spectral
end Analysis
end DifferentialGeometry

end
