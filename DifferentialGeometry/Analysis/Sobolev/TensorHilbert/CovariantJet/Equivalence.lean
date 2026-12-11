module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.AllOrder
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [BoundarylessManifold I M] in
private theorem oneMinusIter_coeff
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (h_compact : IsCompactOperator
      (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g₀ 0 s))
    (S : SmoothCcTensor g₀ 0 s)
    (m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g₀ 0 s) (k : ℕ) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter (I := I) g₀ 0 s k S)) m =
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) m) ^ k *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [oneMinusConnLapSmoothIter_succ,
        oneMinus_coeff (I := I) (M := M) g₀ s h_compact
          (oneMinusConnLapSmoothIter (I := I) g₀ 0 s k S) m,
        ih, pow_succ]
      ring

omit [BoundarylessManifold I M] in
private theorem ccWeight_even
    (g₀ : SmoothRiemannianMetric I M) (s k : ℕ) (S : SmoothCcTensor g₀ 0 s)
    (h_compact : IsCompactOperator
      (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g₀ 0 s)) :
    Summable (fun m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g₀ 0 s =>
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m ((2 * k : ℕ) : ℝ) *
        (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m) ^ 2) := by
  classical
  have hterm :
      (fun m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s =>
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m ((2 * k : ℕ) : ℝ) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m) ^ 2) =
        fun m => (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 s k S)) m) ^ 2 := by
    funext m
    rw [oneMinusIter_coeff (I := I) (M := M) g₀ s h_compact S m k, mul_pow]
    congr 1
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rw [Real.rpow_natCast, mul_comm 2 k, pow_mul, sq]
  rw [hterm]
  exact Tensor.SobolevScale.tensorL2Coeff_summable_sq (I := I) (M := M) h_compact
    (SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter (I := I) g₀ 0 s k S))

omit [BoundarylessManifold I M] in
theorem ccWeight_sum
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ) (S : SmoothCcTensor g₀ 0 s)
    (h_compact : IsCompactOperator
      (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g₀ 0 s)) :
    Summable (fun m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g₀ 0 s =>
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m σ *
        (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m) ^ 2) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (σ / 2)
  have hσk : σ ≤ ((2 * k : ℕ) : ℝ) := by
    have : σ / 2 ≤ (k : ℝ) := hk
    push_cast
    linarith
  exact summable_tensorSobolevWeight_of_even
    (I := I) (M := M)
    (fun m => Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m)
    hσk (ccWeight_even (I := I) (M := M) g₀ s k S h_compact)

def ccTensorToHs (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g₀ 0 s) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 s σ where
  coeff m := Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
    (SmoothCcTensor.toL2 S) m
  weighted_summable := ccWeight_sum (I := I) (M := M) g₀ s σ S
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)

omit [BoundarylessManifold I M] in
@[simp] theorem ccTensorToHs_coeff
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g₀ 0 s)
    (m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g₀ 0 s) :
    (ccTensorToHs (I := I) (M := M) g₀ s σ S).coeff m =
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
      (SmoothCcTensor.toL2 S) m :=
  rfl

omit [BoundarylessManifold I M] in
@[simp] theorem ccTensorToHs_add
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (sigma : ℝ)
    (S T : SmoothCcTensor g₀ 0 s) :
    ccTensorToHs (I := I) (M := M) g₀ s sigma (S + T) =
      ccTensorToHs (I := I) (M := M) g₀ s sigma S +
        ccTensorToHs (I := I) (M := M) g₀ s sigma T := by
  refine Tensor.SobolevScale.TensorHs.ext ?_
  funext m
  rw [Tensor.SobolevScale.TensorHs.add_coeff]
  simp only [ccTensorToHs_coeff]
  rw [show SmoothCcTensor.toL2 (S + T) =
      SmoothCcTensor.toL2 S + SmoothCcTensor.toL2 T from map_add _ _ _,
    Tensor.SobolevScale.tensorL2Coeff_add]

omit [BoundarylessManifold I M] in
@[simp] theorem ccTensorToHs_smul
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (sigma c : ℝ)
    (S : SmoothCcTensor g₀ 0 s) :
    ccTensorToHs (I := I) (M := M) g₀ s sigma (c • S) =
      c • ccTensorToHs (I := I) (M := M) g₀ s sigma S := by
  refine Tensor.SobolevScale.TensorHs.ext ?_
  funext m
  rw [Tensor.SobolevScale.TensorHs.smul_coeff]
  simp only [ccTensorToHs_coeff]
  rw [show SmoothCcTensor.toL2 (c • S) = c • SmoothCcTensor.toL2 S from map_smul _ _ _,
    Tensor.SobolevScale.tensorL2Coeff_smul]

omit [BoundarylessManifold I M] in
private theorem ccToHs_neg
    (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (T : SmoothCcTensor g 0 2) :
    ccTensorToHs (I := I) (M := M) g 2 σ (-T) =
      -ccTensorToHs (I := I) (M := M) g 2 σ T := by
  rw [show -T = (-1 : ℝ) • T by simp, ccTensorToHs_smul]
  simp

omit [BoundarylessManifold I M] in
theorem ccTensorToHs_sub
    (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (T U : SmoothCcTensor g 0 2) :
    ccTensorToHs (I := I) (M := M) g 2 σ (T - U) =
      ccTensorToHs (I := I) (M := M) g 2 σ T -
        ccTensorToHs (I := I) (M := M) g 2 σ U := by
  rw [sub_eq_add_neg, ccTensorToHs_add, ccToHs_neg, sub_eq_add_neg]

omit [BoundarylessManifold I M] in
theorem ccToHs_norm_sq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g₀ 0 s) :
    ‖ccTensorToHs (I := I) (M := M) g₀ s σ S‖ ^ 2 =
      ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m σ *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
            (SmoothCcTensor.toL2 S) m) ^ 2 := by
  rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum]
  exact tsum_congr (fun m => by rw [ccTensorToHs_coeff])

omit [BoundarylessManifold I M] in
theorem cc_partial_le_norm
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (S : SmoothCcTensor g₀ 0 s)
    (F : Finset
      (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g₀ 0 s)) :
    (∑ m ∈ F,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m σ *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
            (SmoothCcTensor.toL2 S) m) ^ 2) ≤
      ‖ccTensorToHs (I := I) (M := M) g₀ s σ S‖ ^ 2 := by
  rw [ccToHs_norm_sq]
  exact (ccTensorToHs (I := I) (M := M) g₀ s σ S).weighted_summable.sum_le_tsum F
    (fun m _ => mul_nonneg (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) m σ)
      (sq_nonneg _))

omit [BoundarylessManifold I M] in
theorem ccToHs_norm_mono
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) {σ τ : ℝ} (hστ : σ ≤ τ)
    (S : SmoothCcTensor g₀ 0 s) :
    ‖ccTensorToHs (I := I) (M := M) g₀ s σ S‖ ≤
      ‖ccTensorToHs (I := I) (M := M) g₀ s τ S‖ := by
  have hnn : 0 ≤ ‖ccTensorToHs (I := I) (M := M) g₀ s τ S‖ := norm_nonneg _
  have hsq : ‖ccTensorToHs (I := I) (M := M) g₀ s σ S‖ ^ 2 ≤
      ‖ccTensorToHs (I := I) (M := M) g₀ s τ S‖ ^ 2 := by
    rw [ccToHs_norm_sq, ccToHs_norm_sq]
    refine Summable.tsum_le_tsum ?_ ?_ ?_
    · intro m
      have hbase : (1 : ℝ) ≤
          1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
            (I := I) (M := M) m := Tensor.SobolevScale.one_le_one_add_lambda (I := I) (M := M) m
      have hw : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m σ ≤
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m τ := by
        unfold Tensor.SobolevScale.tensorSobolevWeight
        exact Real.rpow_le_rpow_of_exponent_le hbase hστ
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    · exact (ccTensorToHs (I := I) (M := M) g₀ s σ S).weighted_summable
    · exact (ccTensorToHs (I := I) (M := M) g₀ s τ S).weighted_summable
  exact le_of_sq_le_sq hsq hnn

omit [BoundarylessManifold I M] in
theorem tensorL2Coeff_rawTensorConnLapIter_eq_neg_lambda_pow_mul
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (h_compact : IsCompactOperator
      (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g₀ 0 s))
    (S : SmoothCcTensor g₀ 0 s)
    (m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g₀ 0 s) (i : ℕ) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)) m =
      (-Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) m) ^ i *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ,
        rawLap_coeff (I := I) (M := M) g₀ s h_compact
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S) m,
        ih, pow_succ]
      ring

omit [BoundarylessManifold I M] in
theorem rawIter_tsum
    (g₀ : SmoothRiemannianMetric I M) (s i : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2 =
      ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
        (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) m) ^ (2 * i) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
            (SmoothCcTensor.toL2 S) m) ^ 2 := by
  classical
  set h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s
  rw [← tensorParseval_l2Coeff_ofCompact_sq (I := I) (M := M) h_compact
    (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S))]
  refine tsum_congr (fun m => ?_)
  rw [tensorL2Coeff_rawTensorConnLapIter_eq_neg_lambda_pow_mul (I := I) (M := M) g₀ s h_compact S m i]
  set c := Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m
  set L := Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
    (I := I) (M := M) m
  rw [mul_pow, ← pow_mul, mul_comm i 2, (even_two_mul i).neg_pow L]

omit [BoundarylessManifold I M] in
theorem covIter_tsum
    (g₀ : SmoothRiemannianMetric I M) (s i : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ‖covGrad (I := I) (M := M) g₀ 0 s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2 =
      ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
        (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
            (I := I) (M := M) m) ^ (2 * i + 1) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
              (SmoothCcTensor.toL2 S) m) ^ 2 := by
  classical
  set h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s
    with hcompact_def
  set U : SmoothCcTensor g₀ 0 s := DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S with hU_def
  have hnorm_sq : ‖covGrad (I := I) (M := M) g₀ 0 s U‖ ^ 2 =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 (s + 1)
        (covGrad (I := I) (M := M) g₀ 0 s U).toFun
        (covGrad (I := I) (M := M) g₀ 0 s U).toFun := by
    rw [SmoothCcTensor.norm_def (covGrad (I := I) (M := M) g₀ 0 s U)]
    exact tensorL2Norm_sq_toFun (I := I) (M := M) g₀ 0 (s + 1)
      (covGrad (I := I) (M := M) g₀ 0 s U)
  rw [hnorm_sq,
    tensorL2Inner_covGrad_self_eq_neg_rawConnLap_inner_covariantTensor (I := I) (M := M) g₀ s U]
  have hraw_eq : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s U =
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S := by
    rw [hU_def, DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ]
  rw [hraw_eq]
  have hinner :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S).toFun U.toFun =
        ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
            (I := I) (M := M) g₀ 0 s,
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
              (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S)) m *
            Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 U) m := by
    have hsymm := SmoothCcTensor.inner_def (I := I) (M := M)
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S) U
    rw [← hsymm]
    rw [← SmoothCcTensor.inner_toL2 (I := I) (M := M)
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S) U]
    set b := Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M) h_compact with hb_def
    have h_par := b.tsum_inner_mul_inner
      (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S))
      (SmoothCcTensor.toL2 U)
    rw [← h_par]
    refine tsum_congr (fun m => ?_)
    rw [Tensor.SobolevScale.tensorL2Coeff_eq_inner (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S)) m,
      Tensor.SobolevScale.tensorL2Coeff_eq_inner (I := I) (M := M) h_compact (SmoothCcTensor.toL2 U) m]
    rw [show (⟪SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S), b m⟫_ℝ : ℝ) =
        ⟪b m, SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s (i + 1) S)⟫_ℝ from
      real_inner_comm _ _]
  rw [hinner, ← tsum_neg]
  refine tsum_congr (fun m => ?_)
  rw [tensorL2Coeff_rawTensorConnLapIter_eq_neg_lambda_pow_mul (I := I) (M := M) g₀ s h_compact S m (i + 1),
    hU_def,
    tensorL2Coeff_rawTensorConnLapIter_eq_neg_lambda_pow_mul (I := I) (M := M) g₀ s h_compact S m i]
  set c := Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m with hc_def
  set L := Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
    (I := I) (M := M) m with hL_def
  have hpow : ((-L) ^ (i + 1) * c) * ((-L) ^ i * c) = (-L) ^ (2 * i + 1) * c ^ 2 := by
    rw [show (2 * i + 1) = (i + 1) + i by ring, pow_add]
    ring
  rw [hpow, (odd_two_mul_add_one i).neg_pow L]
  ring

omit [BoundarylessManifold I M] in
theorem covIter_odd
    (g₀ : SmoothRiemannianMetric I M) (s i : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ‖covGrad (I := I) (M := M) g₀ 0 s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
      ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * i + 1 : ℕ) : ℝ) S‖ := by
  classical
  set h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s
    with hcompact_def
  have hnn : 0 ≤ ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * i + 1 : ℕ) : ℝ) S‖ :=
    norm_nonneg _
  have hsq :
      ‖covGrad (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2 ≤
        ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * i + 1 : ℕ) : ℝ) S‖ ^ 2 := by
    rw [covIter_tsum (I := I) (M := M) g₀ s i S,
      ccToHs_norm_sq]
    refine Summable.tsum_le_tsum ?_ ?_ ?_
    · intro m
      set c := Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m with hc_def
      have hbase_nn : (0 : ℝ) ≤
          Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
            (I := I) (M := M) m :=
        tensor_lambda_nonneg (I := I) (M := M) m
      have hbase_le :
          Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m ≤
            1 +
              Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
                (I := I) (M := M) m := by linarith
      have hweight_eq : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m ((2 * i + 1 : ℕ) : ℝ) =
          (1 +
              Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
                (I := I) (M := M) m) ^ (2 * i + 1) := by
        unfold Tensor.SobolevScale.tensorSobolevWeight
        rw [Real.rpow_natCast]
      rw [hweight_eq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hbase_nn hbase_le (2 * i + 1)) (sq_nonneg c)
    · have hsummable := (ccTensorToHs (I := I) (M := M) g₀ s
        ((2 * i + 1 : ℕ) : ℝ) S).weighted_summable
      refine Summable.of_nonneg_of_le ?_ ?_ hsummable
      · intro m
        have hbase_nn : (0 : ℝ) ≤
            Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m :=
          tensor_lambda_nonneg (I := I) (M := M) m
        positivity
      · intro m
        have hbase_nn : (0 : ℝ) ≤
            Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m :=
          tensor_lambda_nonneg (I := I) (M := M) m
        have hbase_le :
            Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
                (I := I) (M := M) m ≤
              1 +
                Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
                  (I := I) (M := M) m := by linarith
        have hweight_eq : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m ((2 * i + 1 : ℕ) : ℝ) =
            (1 +
                Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
                  (I := I) (M := M) m) ^ (2 * i + 1) := by
          unfold Tensor.SobolevScale.tensorSobolevWeight
          rw [Real.rpow_natCast]
        rw [hweight_eq]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hbase_nn hbase_le (2 * i + 1)) (sq_nonneg _)
    · exact (ccTensorToHs (I := I) (M := M) g₀ s
        ((2 * i + 1 : ℕ) : ℝ) S).weighted_summable
  exact le_of_sq_le_sq hsq hnn

omit [BoundarylessManifold I M] in
theorem rawIter_even
    (g₀ : SmoothRiemannianMetric I M) (s i : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
      ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * i : ℕ) : ℝ) S‖ := by
  classical
  set h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s
    with hcompact_def
  have hnn : 0 ≤ ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * i : ℕ) : ℝ) S‖ :=
    norm_nonneg _
  have hsq :
      ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2 ≤
        ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * i : ℕ) : ℝ) S‖ ^ 2 := by
    rw [ccToHs_norm_sq,
      ← tensorParseval_l2Coeff_ofCompact_sq (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S))]
    refine Summable.tsum_le_tsum ?_ ?_ ?_
    · intro m
      rw [tensorL2Coeff_rawTensorConnLapIter_eq_neg_lambda_pow_mul (I := I) (M := M) g₀ s h_compact S m i]
      set c := Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 S) m
      have hbase_nn : (0 : ℝ) ≤
          Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
            (I := I) (M := M) m :=
        tensor_lambda_nonneg (I := I) (M := M) m
      have hbase_le :
          Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m ≤
            1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m := by linarith
      have hlhs_eq :
          ((-Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ i * c) ^ 2 =
            (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ (2 * i) * c ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm i 2,
          (even_two_mul i).neg_pow
            (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m)]
      rw [hlhs_eq]
      have hweight_eq : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m ((2 * i : ℕ) : ℝ) =
          (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
            (I := I) (M := M) m) ^ (2 * i) := by
        unfold Tensor.SobolevScale.tensorSobolevWeight
        rw [Real.rpow_natCast]
      rw [hweight_eq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hbase_nn hbase_le (2 * i)) (sq_nonneg c)
    · exact Tensor.SobolevScale.tensorL2Coeff_summable_sq (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S))
    · exact (ccTensorToHs (I := I) (M := M) g₀ s
        ((2 * i : ℕ) : ℝ) S).weighted_summable
  exact le_of_sq_le_sq hsq hnn

private theorem mode_le_jet
    (g₀ : SmoothRiemannianMetric I M) (s j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
            (I := I) (M := M) g₀ 0 s,
          (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ j *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 S) m) ^ 2 ≤
          C * (∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by
  classical
  rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
  · obtain ⟨Cfun, hCfun_nn, hCfun⟩ :=
      exists_iteratedCovGrad_rawConnLapIter_l2Norm_le (I := I) (M := M) g₀ i s
    refine ⟨(Cfun 0) ^ 2, by positivity, fun S => ?_⟩
    have hj : j = 2 * i := by omega
    have htsum :
        ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
            (I := I) (M := M) g₀ 0 s,
          (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ j *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 S) m) ^ 2 =
          ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2 := by
      rw [rawIter_tsum (I := I) (M := M) g₀ s i S, hj]
    rw [htsum]
    have hnorm_le : ‖SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
        Cfun 0 * ∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
      have h := hCfun 0 S
      rw [iteratedCovGrad_zero (I := I) g₀ 0 s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)] at h
      rw [SmoothCcTensor.norm_toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)]
      have hrange : 2 * i + 0 + 1 = j + 1 := by omega
      rw [hrange] at h
      exact h
    have hsum_nn : 0 ≤
        ∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hnn : 0 ≤ ‖SmoothCcTensor.toL2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ := norm_nonneg _
    calc ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2
        ≤ (Cfun 0 * ∑ a ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by
          apply sq_le_sq'
          · linarith [mul_nonneg (hCfun_nn 0) hsum_nn]
          · exact hnorm_le
      _ = (Cfun 0) ^ 2 * (∑ a ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by ring
  · obtain ⟨Cfun, hCfun_nn, hCfun⟩ :=
      exists_iteratedCovGrad_rawConnLapIter_l2Norm_le (I := I) (M := M) g₀ i s
    refine ⟨(Cfun 1) ^ 2, by positivity, fun S => ?_⟩
    have hj : j = 2 * i + 1 := by omega
    have htsum :
        ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
            (I := I) (M := M) g₀ 0 s,
          (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ j *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
                (SmoothCcTensor.toL2 S) m) ^ 2 =
          ‖covGrad (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2 := by
      rw [covIter_tsum (I := I) (M := M) g₀ s i S, hj]
    rw [htsum]
    have hnorm_le : ‖covGrad (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
        Cfun 1 * ∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := by
      have h := hCfun 1 S
      have hcov : iteratedCovGrad (I := I) g₀ 0 s 1
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S) =
          covGrad (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S) := rfl
      rw [hcov] at h
      have hrange : 2 * i + 1 + 1 = j + 1 := by omega
      rw [hrange] at h
      exact h
    have hsum_nn : 0 ≤
        ∑ a ∈ Finset.range (j + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hnn : 0 ≤ ‖covGrad (I := I) (M := M) g₀ 0 s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ := norm_nonneg _
    calc ‖covGrad (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ^ 2
        ≤ (Cfun 1 * ∑ a ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by
          apply sq_le_sq'
          · linarith [mul_nonneg (hCfun_nn 1) hsum_nn]
          · exact hnorm_le
      _ = (Cfun 1) ^ 2 * (∑ a ∈ Finset.range (j + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 := by ring

omit [BoundarylessManifold I M] in
theorem summable_lambda_pow_mul_tensorL2Coeff_sq
    (g₀ : SmoothRiemannianMetric I M) (s j : ℕ) (S : SmoothCcTensor g₀ 0 s) :
    Summable (fun m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g₀ 0 s =>
      (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) m) ^ j *
        (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
          (SmoothCcTensor.toL2 S) m) ^ 2) := by
  have hfull := (ccTensorToHs (I := I) (M := M) g₀ s (j : ℝ) S).weighted_summable
  refine Summable.of_nonneg_of_le ?_ ?_ hfull
  · intro m
    have hbase_nn : (0 : ℝ) ≤
        Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) m := tensor_lambda_nonneg (I := I) (M := M) m
    positivity
  · intro m
    have hbase_nn : (0 : ℝ) ≤
        Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) m := tensor_lambda_nonneg (I := I) (M := M) m
    have hbase_le :
        Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
            (I := I) (M := M) m ≤
          1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
            (I := I) (M := M) m := by linarith
    have hweight : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m (j : ℝ) =
        (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) m) ^ j := by
      unfold Tensor.SobolevScale.tensorSobolevWeight
      rw [Real.rpow_natCast]
    rw [hweight, ccTensorToHs_coeff]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hbase_nn hbase_le j) (sq_nonneg _)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem iteratedCovGrad_comp_norm_zero
    (g₀ : SmoothRiemannianMetric I M) (s j i : ℕ)
    (S : SmoothCcTensor g₀ 0 s) :
    ‖iteratedCovGrad (I := I) g₀ 0 (s + j) i
        (iteratedCovGrad (I := I) g₀ 0 s j S)‖ =
      ‖iteratedCovGrad (I := I) g₀ 0 s (j + i) S‖ := by
  have hsq :
      ‖iteratedCovGrad (I := I) g₀ 0 (s + j) i
          (iteratedCovGrad (I := I) g₀ 0 s j S)‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g₀ 0 s (j + i) S‖ ^ 2 := by
    simp only [SmoothCcTensor.norm_def]
    rw [Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g₀ 0 ((s + j) + i),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g₀ 0 (s + (j + i))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simpa only [Nat.add_assoc] using
      Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp
        (I := I) (M := M) g₀ 0 s j i S x
  have h1 : 0 ≤ ‖iteratedCovGrad (I := I) g₀ 0 (s + j) i
      (iteratedCovGrad (I := I) g₀ 0 s j S)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖iteratedCovGrad (I := I) g₀ 0 s (j + i) S‖ := norm_nonneg _
  nlinarith [hsq, h1, h2]


omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
theorem norm_iteratedCovGrad_eq_of_eq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) {n n' : ℕ} (h : n = n')
    (S : SmoothCcTensor g₀ 0 s) :
    ‖iteratedCovGrad (I := I) g₀ 0 s n S‖ = ‖iteratedCovGrad (I := I) g₀ 0 s n' S‖ := by
  subst h
  rfl

private theorem jet_even
    (g₀ : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * k : ℕ) : ℝ) S‖ := by
  classical
  obtain ⟨Cg, hCg_nn, hCg⟩ :=
    exists_iteratedCovGrad_l2Norm_le_sum_rawConnLapIter (I := I) g₀ s k
  refine ⟨((2 * k + 1 : ℕ) : ℝ) * (Cg * (k + 1)), by positivity, fun S => ?_⟩
  set Nspec : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * k : ℕ) : ℝ) S‖ with hNspec_def
  have hNspec_nn : 0 ≤ Nspec := norm_nonneg _
  have hlap_le : ∀ i ∈ Finset.range (k + 1),
      Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S).toFun ≤
        Nspec := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have heq : Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S).toFun =
        ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ :=
      (DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
        (I := I) (M := M) g₀ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)).trans
        (SmoothCcTensor.norm_toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)).symm
    rw [heq]
    have h1 : ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
        ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * i : ℕ) : ℝ) S‖ :=
      rawIter_even (I := I) (M := M) g₀ s i S
    have h2 : ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * i : ℕ) : ℝ) S‖ ≤
        Nspec := by
      rw [hNspec_def]
      refine ccToHs_norm_mono (I := I) (M := M) g₀ s ?_ S
      have : (2 * i : ℕ) ≤ (2 * k : ℕ) := by omega
      exact_mod_cast this
    exact le_trans h1 h2
  have hlapsum : ∑ i ∈ Finset.range (k + 1),
      Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S).toFun ≤
        ((k + 1 : ℕ) : ℝ) * Nspec := by
    calc ∑ i ∈ Finset.range (k + 1),
          Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S).toFun
        ≤ ∑ _i ∈ Finset.range (k + 1), Nspec := Finset.sum_le_sum hlap_le
      _ = ((k + 1 : ℕ) : ℝ) * Nspec := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hjet_le : ∀ j ∈ Finset.range (2 * k + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤ Cg * (((k + 1 : ℕ) : ℝ) * Nspec) := by
    intro j hj
    have hj2k : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hgj := hCg j hj2k S
    have heqj : Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 (s + j)
          (iteratedCovGrad (I := I) g₀ 0 s j S).toFun =
        ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ :=
      (SmoothCcTensor.norm_def (iteratedCovGrad (I := I) g₀ 0 s j S)).symm
    rw [heqj] at hgj
    exact le_trans hgj (mul_le_mul_of_nonneg_left hlapsum hCg_nn)
  calc ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖
      ≤ ∑ _j ∈ Finset.range (2 * k + 1), Cg * (((k + 1 : ℕ) : ℝ) * Nspec) :=
        Finset.sum_le_sum hjet_le
    _ = ((2 * k + 1 : ℕ) : ℝ) * (Cg * (((k + 1 : ℕ) : ℝ) * Nspec)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((2 * k + 1 : ℕ) : ℝ) * (Cg * (k + 1)) * Nspec := by push_cast; ring

private theorem jet_odd
    (g₀ : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ∑ j ∈ Finset.range (2 * k + 1 + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * k + 1 : ℕ) : ℝ) S‖ := by
  classical
  obtain ⟨Clow, hClow_nn, hClow⟩ := jet_even (I := I) (M := M) g₀ s k
  obtain ⟨Cgard, hCgard_nn, hCgard⟩ :=
    exists_iteratedCovGrad_l2Norm_le_sum_rawConnLapIter (I := I) g₀ (s + 1) k
  obtain ⟨Ceven, hCeven_nn, hCeven⟩ := jet_even (I := I) (M := M) g₀ s k
  have hcommfam : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
            covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
          C * ∑ a ∈ Finset.range (2 * i), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
    fun i => exists_rawConnLapIter_covGrad_commutator_l2Norm_le (I := I) (M := M) g₀ s i
  set Ccomm : ℕ → ℝ := fun i => Classical.choose (hcommfam i) with hCcomm_def
  have hCcomm_nn : ∀ i, 0 ≤ Ccomm i := fun i => (Classical.choose_spec (hcommfam i)).1
  have hCcomm : ∀ i, ∀ S : SmoothCcTensor g₀ 0 s,
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
          covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
        Ccomm i * ∑ a ∈ Finset.range (2 * i), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
    fun i => (Classical.choose_spec (hcommfam i)).2
  set Ccommsum : ℝ := ∑ i ∈ Finset.range (k + 1), Ccomm i with hCcommsum_def
  have hCcommsum_nn : 0 ≤ Ccommsum :=
    Finset.sum_nonneg (fun i _ => hCcomm_nn i)
  refine ⟨Clow + Cgard * (((k + 1 : ℕ) : ℝ) + Ccommsum * Ceven), by positivity,
    fun S => ?_⟩
  set Nspec : ℝ :=
    ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * k + 1 : ℕ) : ℝ) S‖
    with hNspec_def
  have hNspec_nn : 0 ≤ Nspec := norm_nonneg _
  have hccmono : ∀ (σ : ℕ), σ ≤ 2 * k + 1 →
      ‖ccTensorToHs (I := I) (M := M) g₀ s ((σ : ℕ) : ℝ) S‖ ≤ Nspec := by
    intro σ hσ
    rw [hNspec_def]
    refine ccToHs_norm_mono (I := I) (M := M) g₀ s ?_ S
    have : (σ : ℕ) ≤ (2 * k + 1 : ℕ) := hσ
    exact_mod_cast this
  have hlow_le : ‖ccTensorToHs (I := I) (M := M) g₀ s ((2 * k : ℕ) : ℝ) S‖ ≤
      Nspec := by
    exact hccmono (2 * k) (by omega)
  have hlowsum : ∑ j ∈ Finset.range (2 * k + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤ Clow * Nspec := by
    refine le_trans (hClow S) ?_
    exact mul_le_mul_of_nonneg_left hlow_le hClow_nn
  have heven_le : ∑ j ∈ Finset.range (2 * k + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤ Ceven * Nspec := by
    refine le_trans (hCeven S) ?_
    exact mul_le_mul_of_nonneg_left hlow_le hCeven_nn
  have hccoeff_le : ∀ i ∈ Finset.range (k + 1),
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
          (covGrad (I := I) (M := M) g₀ 0 s S)‖ ≤
        (1 + Ccomm i * Ceven) * Nspec := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) =
          covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S) +
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
              covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)) := by
      abel
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    have hmain : ‖covGrad (I := I) (M := M) g₀ 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤ Nspec := by
      refine le_trans
        (covIter_odd (I := I) (M := M) g₀ s i S) ?_
      exact hccmono (2 * i + 1) (by omega)
    have hcomm := hCcomm i S
    have hsub_le : 2 * i ≤ 2 * k + 1 := by omega
    have hsubrange : ∑ a ∈ Finset.range (2 * i),
          ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ ≤
        ∑ a ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun a => ‖iteratedCovGrad (I := I) g₀ 0 s a S‖)
        (Finset.range_mono hsub_le) (fun a _ _ => norm_nonneg _)
    have hcommterm :
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
            covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ ≤
          Ccomm i * Ceven * Nspec := by
      calc ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
              (covGrad (I := I) (M := M) g₀ 0 s S) -
              covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖
          ≤ Ccomm i * ∑ a ∈ Finset.range (2 * i),
              ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ := hcomm
        _ ≤ Ccomm i * ∑ a ∈ Finset.range (2 * k + 1),
              ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
            mul_le_mul_of_nonneg_left hsubrange (hCcomm_nn i)
        _ ≤ Ccomm i * (Ceven * Nspec) :=
            mul_le_mul_of_nonneg_left heven_le (hCcomm_nn i)
        _ = Ccomm i * Ceven * Nspec := by ring
    calc ‖covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖ +
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i (covGrad (I := I) (M := M) g₀ 0 s S) -
            covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 s i S)‖
        ≤ Nspec + Ccomm i * Ceven * Nspec :=
          add_le_add hmain hcommterm
      _ = (1 + Ccomm i * Ceven) * Nspec := by ring
  have htop_le : ‖iteratedCovGrad (I := I) g₀ 0 s (2 * k + 1) S‖ ≤
      Cgard * (((k + 1 : ℕ) : ℝ) + Ccommsum * Ceven) * Nspec := by
    have hbridge : ‖iteratedCovGrad (I := I) g₀ 0 s (2 * k + 1) S‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) (2 * k)
          (covGrad (I := I) (M := M) g₀ 0 s S)‖ := by
      have h := iteratedCovGrad_comp_norm_zero (I := I) (M := M) g₀ s 1 (2 * k) S
      have hcov : covGrad (I := I) (M := M) g₀ 0 s S =
          iteratedCovGrad (I := I) g₀ 0 s 1 S := rfl
      have horder : ‖iteratedCovGrad (I := I) g₀ 0 s (2 * k + 1) S‖ =
          ‖iteratedCovGrad (I := I) g₀ 0 s (1 + 2 * k) S‖ :=
        norm_iteratedCovGrad_eq_of_eq (I := I) (M := M) g₀ s (by omega) S
      rw [horder, ← h, hcov]
    rw [hbridge]
    have hgard := hCgard (2 * k) (le_refl _) (covGrad (I := I) (M := M) g₀ 0 s S)
    have hgard' : ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) (2 * k)
          (covGrad (I := I) (M := M) g₀ 0 s S)‖ ≤
        Cgard * ∑ i ∈ Finset.range (k + 1),
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
            (covGrad (I := I) (M := M) g₀ 0 s S)‖ := by
      have heq1 : Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g₀ 0 ((s + 1) + 2 * k)
            (iteratedCovGrad (I := I) g₀ 0 (s + 1) (2 * k)
              (covGrad (I := I) (M := M) g₀ 0 s S)).toFun =
          ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) (2 * k)
            (covGrad (I := I) (M := M) g₀ 0 s S)‖ :=
        DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm (I := I) (M := M) g₀
          (iteratedCovGrad (I := I) g₀ 0 (s + 1) (2 * k)
            (covGrad (I := I) (M := M) g₀ 0 s S))
      rw [← heq1]
      refine le_trans hgard ?_
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hCgard_nn
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
        (I := I) (M := M) g₀
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
          (covGrad (I := I) (M := M) g₀ 0 s S))
    have hsumcoeff : ∑ i ∈ Finset.range (k + 1),
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
            (covGrad (I := I) (M := M) g₀ 0 s S)‖ ≤
        (((k + 1 : ℕ) : ℝ) + Ccommsum * Ceven) * Nspec := by
      calc ∑ i ∈ Finset.range (k + 1),
            ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
              (covGrad (I := I) (M := M) g₀ 0 s S)‖
          ≤ ∑ i ∈ Finset.range (k + 1), (1 + Ccomm i * Ceven) * Nspec :=
            Finset.sum_le_sum hccoeff_le
        _ = ∑ i ∈ Finset.range (k + 1), (Nspec + (Ccomm i) * (Ceven * Nspec)) :=
            Finset.sum_congr rfl (fun i _ => by ring)
        _ = (((k + 1 : ℕ) : ℝ) + Ccommsum * Ceven) * Nspec := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.sum_mul]
            rw [hCcommsum_def]
            ring
    calc ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) (2 * k)
          (covGrad (I := I) (M := M) g₀ 0 s S)‖
        ≤ Cgard * ∑ i ∈ Finset.range (k + 1),
            ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g₀ 0 (s + 1) i
              (covGrad (I := I) (M := M) g₀ 0 s S)‖ := hgard'
      _ ≤ Cgard * ((((k + 1 : ℕ) : ℝ) + Ccommsum * Ceven) * Nspec) :=
          mul_le_mul_of_nonneg_left hsumcoeff hCgard_nn
      _ = Cgard * (((k + 1 : ℕ) : ℝ) + Ccommsum * Ceven) * Nspec := by ring
  rw [Finset.sum_range_succ (fun j => ‖iteratedCovGrad (I := I) g₀ 0 s j S‖) (2 * k + 1)]
  calc ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ +
        ‖iteratedCovGrad (I := I) g₀ 0 s (2 * k + 1) S‖
      ≤ Clow * Nspec + Cgard * (((k + 1 : ℕ) : ℝ) + Ccommsum * Ceven) * Nspec :=
        add_le_add hlowsum htop_le
    _ = (Clow + Cgard * (((k + 1 : ℕ) : ℝ) + Ccommsum * Ceven)) * Nspec := by ring

theorem iteratedCovGrad_sum_le_spectralNorm
    (g₀ : SmoothRiemannianMetric I M) (s n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ := by
  classical
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨C, hC_nn, hC⟩ := jet_even (I := I) (M := M) g₀ s k
    refine ⟨C, hC_nn, fun S => ?_⟩
    have hn2k : n = 2 * k := by omega
    subst hn2k
    exact hC S
  · obtain ⟨C, hC_nn, hC⟩ := jet_odd (I := I) (M := M) g₀ s k
    refine ⟨C, hC_nn, fun S => ?_⟩
    have hn : n = 2 * k + 1 := by omega
    subst hn
    exact hC S

theorem spectralNorm_le_iteratedCovGrad_sum
    (g₀ : SmoothRiemannianMetric I M) (s n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g₀ 0 s,
        ‖ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ ≤
          C * ∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ := by
  classical
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := mode_le_jet (I := I) (M := M) g₀ s 0
  obtain ⟨Cₙ, hCₙ_nn, hCₙ⟩ := mode_le_jet (I := I) (M := M) g₀ s n
  set F : ℝ := (2 : ℝ) ^ (n - 1) with hF_def
  have hF_nn : 0 ≤ F := by rw [hF_def]; positivity
  have hcoef_nn : 0 ≤ F * (C₀ + Cₙ) :=
    mul_nonneg hF_nn (add_nonneg hC₀_nn hCₙ_nn)
  refine ⟨Real.sqrt (F * (C₀ + Cₙ)), Real.sqrt_nonneg _, fun S => ?_⟩
  set Sall : ℝ := ∑ j ∈ Finset.range (n + 1),
    ‖iteratedCovGrad (I := I) g₀ 0 s j S‖ with hSall_def
  have hSall_nn : 0 ≤ Sall := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set term : ℕ →
      Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g₀ 0 s → ℝ := fun j m =>
    (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
        (I := I) (M := M) m) ^ j *
      (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
        (SmoothCcTensor.toL2 S) m) ^ 2 with hterm_def
  set mass : ℕ → ℝ := fun j => ∑' m, term j m with hmass_def
  have hterm_sum (j : ℕ) : Summable (term j) := by
    simpa only [hterm_def] using summable_lambda_pow_mul_tensorL2Coeff_sq (I := I) (M := M) g₀ s j S
  have hsum₀ : ∑ a ∈ Finset.range (0 + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ ≤ Sall := by
    rw [hSall_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    exact Finset.range_mono (by omega)
  have hsum₀_nn : 0 ≤ ∑ a ∈ Finset.range (0 + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s a S‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hmass₀ : mass 0 ≤ C₀ * Sall ^ 2 := by
    have hbase := hC₀ S
    have hsq : (∑ a ∈ Finset.range (0 + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 ≤ Sall ^ 2 :=
      pow_le_pow_left₀ hsum₀_nn hsum₀ 2
    refine (show mass 0 ≤ C₀ * (∑ a ∈ Finset.range (0 + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 s a S‖) ^ 2 from ?_).trans ?_
    · simpa only [hmass_def, hterm_def] using hbase
    · exact mul_le_mul_of_nonneg_left hsq hC₀_nn
  have hmassₙ : mass n ≤ Cₙ * Sall ^ 2 := by
    simpa only [hmass_def, hterm_def, hSall_def] using hCₙ S
  have hmass : mass 0 + mass n ≤ (C₀ + Cₙ) * Sall ^ 2 := by
    calc mass 0 + mass n ≤ C₀ * Sall ^ 2 + Cₙ * Sall ^ 2 :=
        add_le_add hmass₀ hmassₙ
      _ = (C₀ + Cₙ) * Sall ^ 2 := by ring
  have hrhs_sum : Summable (fun m => F * (term 0 m + term n m)) :=
    (hterm_sum 0).add (hterm_sum n) |>.mul_left F
  have hsq_le :
      ‖ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ ^ 2 ≤
        F * (C₀ + Cₙ) * Sall ^ 2 := by
    rw [ccToHs_norm_sq]
    calc
      ∑' m : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 s,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m (n : ℝ) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
            (SmoothCcTensor.toL2 S) m) ^ 2
          ≤ ∑' m, F * (term 0 m + term n m) := by
            refine Summable.tsum_le_tsum (fun m => ?_)
              (ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S).weighted_summable
              hrhs_sum
            set L : ℝ :=
              Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
                (I := I) (M := M) m with hL_def
            set c : ℝ := Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 s)
              (SmoothCcTensor.toL2 S) m with hc_def
            have hL_nn : 0 ≤ L := tensor_lambda_nonneg (I := I) (M := M) m
            have hpow : (1 + L) ^ n ≤ F * (1 ^ n + L ^ n) := by
              rw [hF_def]
              exact add_pow_le (by norm_num) hL_nn n
            have hc_nn : 0 ≤ c ^ 2 := sq_nonneg c
            have hweight : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m (n : ℝ) =
                (1 + L) ^ n := by
              unfold Tensor.SobolevScale.tensorSobolevWeight
              rw [Real.rpow_natCast, hL_def]
            rw [hweight]
            calc (1 + L) ^ n * c ^ 2 ≤ (F * (1 ^ n + L ^ n)) * c ^ 2 :=
                mul_le_mul_of_nonneg_right hpow hc_nn
              _ = F * (term 0 m + term n m) := by
                rw [hterm_def, hL_def, hc_def]
                ring
      _ = F * (mass 0 + mass n) := by
          rw [tsum_mul_left, Summable.tsum_add (hterm_sum 0) (hterm_sum n)]
      _ ≤ F * ((C₀ + Cₙ) * Sall ^ 2) :=
          mul_le_mul_of_nonneg_left hmass hF_nn
      _ = F * (C₀ + Cₙ) * Sall ^ 2 := by ring
  have hrhs_nn : 0 ≤ Real.sqrt (F * (C₀ + Cₙ)) * Sall :=
    mul_nonneg (Real.sqrt_nonneg _) hSall_nn
  have hsqrt_sq : (Real.sqrt (F * (C₀ + Cₙ)) * Sall) ^ 2 =
      F * (C₀ + Cₙ) * Sall ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcoef_nn]
  have hnorm_nn : 0 ≤ ‖ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ :=
    norm_nonneg _
  have hsquare : ‖ccTensorToHs (I := I) (M := M) g₀ s (n : ℝ) S‖ ^ 2 ≤
      (Real.sqrt (F * (C₀ + Cₙ)) * Sall) ^ 2 := by
    rw [hsqrt_sq]
    exact hsq_le
  have hsqrt := Real.sqrt_le_sqrt hsquare
  rw [Real.sqrt_sq hnorm_nn, Real.sqrt_sq hrhs_nn] at hsqrt
  simpa only [hSall_def] using hsqrt


end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet

namespace DifferentialGeometry.Analysis.Sobolev

open scoped _root_.Manifold
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_spectralSobolevNorm_equiv_iteratedCovGrad_sum
    (g : SmoothRiemannianMetric I M) (s n : ℕ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      (∀ S : SmoothCcTensor g 0 s,
        ‖TensorHilbert.CovariantJet.ccTensorToHs g s (n : ℝ) S‖ ≤
          C * ∑ j ∈ Finset.range (n + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s j S‖) ∧
      (∀ S : SmoothCcTensor g 0 s,
        ∑ j ∈ Finset.range (n + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s j S‖ ≤
          D * ‖TensorHilbert.CovariantJet.ccTensorToHs g s (n : ℝ) S‖) := by
  obtain ⟨C, hC, hCbound⟩ :=
    TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g s n
  obtain ⟨D, hD, hDbound⟩ :=
    TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g s n
  exact ⟨C, D, hC, hD, hCbound, hDbound⟩

end DifferentialGeometry.Analysis.Sobolev
