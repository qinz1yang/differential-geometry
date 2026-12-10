module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Counting.Diagonal
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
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
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq_eq_tensorInnerPointwise)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Counting
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private noncomputable def scalarCombo
    (g : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ) :
    SmoothCcTensor g 0 0 :=
  ∑ i ∈ F, c i • eigenvectorSmooth (I := I) (M := M) g 0 0 i

omit [BoundarylessManifold I M] in
private lemma combo_hs
    (g : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ)
    (σ : ℝ) (hσ : 0 ≤ σ) :
    Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 σ
        (scalarCombo (I := I) (M := M) g F c) =
      ∑ i ∈ F, c i •
        Tensor.SobolevScale.tensorHsBasisVec (I := I) (M := M)
          (g := g) (r := 0) (s := 0) σ i := by
  rw [← ccToHsLin_apply]
  simp only [scalarCombo, map_sum, map_smul, ccToHsLin_apply,
    ccToHs_eigen (I := I) (M := M) g 0 hσ]

omit [BoundarylessManifold I M] in
private lemma combo_val
    (g : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ)
    (x : M) :
    TensorRSField.scalar0
        (scalarCombo (I := I) (M := M) g F c).toSection x =
      ∑ i ∈ F, c i * TensorRSField.scalar0
        (eigenvectorSmooth (I := I) (M := M) g 0 0 i).toSection x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      simp [scalarCombo]
  | @insert i F hi ih =>
      unfold scalarCombo at ih ⊢
      simp [hi, ih, smul_eq_mul]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
open scoped Classical in
private lemma basis_sum_coeff
    (g : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ)
    (σ : ℝ) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) :
    (∑ j ∈ F, c j •
      Tensor.SobolevScale.tensorHsBasisVec (I := I) (M := M)
        (g := g) (r := 0) (s := 0) σ j).coeff i =
      if i ∈ F then c i else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      simp
  | @insert j F hj ih =>
      rw [Finset.sum_insert hj]
      simp only [Tensor.SobolevScale.TensorHs.add_coeff, Tensor.SobolevScale.TensorHs.smul_coeff,
        Tensor.SobolevScale.tensorHsBasisVec_coeff]
      by_cases hij : i = j
      · subst i
        rw [ih, ite_eq_right hj]
        simp [hj]
      · simp [hij, ih]

omit [BoundarylessManifold I M] in
private lemma combo_norm_sq
    (g : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ)
    (σ : ℝ) (hσ : 0 ≤ σ) :
    ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 σ
        (scalarCombo (I := I) (M := M) g F c)‖ ^ 2 =
      ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ * (c i) ^ 2 := by
  rw [combo_hs (I := I) (M := M) g F c σ hσ,
    Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum]
  rw [tsum_eq_sum (s := F) (f := fun i =>
    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
      ((∑ j ∈ F, c j •
        Tensor.SobolevScale.tensorHsBasisVec (I := I) (M := M)
          (g := g) (r := 0) (s := 0) σ j).coeff i) ^ 2) ?_]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [basis_sum_coeff (I := I) (M := M), ite_eq_left hi]
  · intro i hi
    change Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
      ((∑ j ∈ F, c j •
        Tensor.SobolevScale.tensorHsBasisVec (I := I) (M := M)
          (g := g) (r := 0) (s := 0) σ j).coeff i) ^ 2 = 0
    rw [basis_sum_coeff (I := I) (M := M), ite_eq_right hi]
    ring

omit [BoundarylessManifold I M] in
theorem scalar_diag_le
    (g : SmoothRiemannianMetric I M) :
    ∃ (q : ℕ) (B : ℝ), 0 ≤ B ∧
      ∃ count : ℝ → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0),
        (∀ (Λ : ℝ) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0),
          1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i < Λ →
            i ∈ count Λ) ∧
        (∀ (Λ : ℝ) (x : M),
          diagonalKernel (I := I) (M := M) g 0 0 (count Λ) x ≤
            B * Λ ^ q) := by
  classical
  let k : ℕ := Module.finrank ℝ E / 2 + 1
  let count : ℝ → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0) :=
    fun Λ =>
      (Intrinsic.TensorHsInterpolationLimit.tensorEigenIdx_one_add_lambda_lt_finite
        (I := I) (M := M) g 0 0 Λ).toFinset
  obtain ⟨C, hC, hpoint⟩ := scalar0_abs_le_hs (I := I) (M := M) g
  refine ⟨2 * k, C ^ 2, sq_nonneg C, count, ?_, ?_⟩
  · intro Λ i hi
    change i ∈ (Intrinsic.TensorHsInterpolationLimit.tensorEigenIdx_one_add_lambda_lt_finite
      (I := I) (M := M) g 0 0 Λ).toFinset
    rw [(Intrinsic.TensorHsInterpolationLimit.tensorEigenIdx_one_add_lambda_lt_finite
      (I := I) (M := M) g 0 0 Λ).mem_toFinset]
    exact hi
  · intro Λ x
    by_cases hΛ : 1 < Λ
    · let F := count Λ
      let c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0 → ℝ :=
        fun i => TensorRSField.scalar0
          (eigenvectorSmooth (I := I) (M := M) g 0 0 i).toSection x
      let S : ℝ := ∑ i ∈ F, (c i) ^ 2
      have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
      have hkernel :
          diagonalKernel (I := I) (M := M) g 0 0 F x = S := by
        unfold diagonalKernel S
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← scalar0_fiber_sq (I := I) (M := M) g
          (eigenvectorSmooth (I := I) (M := M) g 0 0 i) x]
        symm
        rw [riemannianFiberNormSq_eq_tensorInnerPointwise]
        rfl
      have hvalue :
          TensorRSField.scalar0
              (scalarCombo (I := I) (M := M) g F c).toSection x = S := by
        rw [combo_val (I := I) (M := M) g F c x]
        unfold S
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change c i * c i = c i ^ 2
        ring
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hpoint' :
          S ≤ C * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (k : ℝ)
            (scalarCombo (I := I) (M := M) g F c)‖ := by
        have h := hpoint (scalarCombo (I := I) (M := M) g F c) x
        rw [hvalue, abs_of_nonneg hS] at h
        exact h
      have hpoint_sq :
          S ^ 2 ≤ C ^ 2 *
            ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (k : ℝ)
              (scalarCombo (I := I) (M := M) g F c)‖ ^ 2 := by
        have hright : 0 ≤ C *
            ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (k : ℝ)
              (scalarCombo (I := I) (M := M) g F c)‖ :=
          mul_nonneg hC (norm_nonneg _)
        have hsquare := pow_le_pow_left₀ hS hpoint' 2
        nlinarith
      have hnorm :
          ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (k : ℝ)
              (scalarCombo (I := I) (M := M) g F c)‖ ^ 2 ≤
            Λ ^ k * S := by
        rw [combo_norm_sq (I := I) (M := M) g F c (k : ℝ) hk_nonneg]
        unfold S
        calc
          ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : ℝ) *
                (c i) ^ 2 ≤
              ∑ i ∈ F, Λ ^ k * (c i) ^ 2 := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hi_lt :
                1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i < Λ := by
              change i ∈ (Intrinsic.TensorHsInterpolationLimit.tensorEigenIdx_one_add_lambda_lt_finite
                (I := I) (M := M) g 0 0 Λ).toFinset at hi
              rw [(Intrinsic.TensorHsInterpolationLimit.tensorEigenIdx_one_add_lambda_lt_finite
                (I := I) (M := M) g 0 0 Λ).mem_toFinset] at hi
              exact hi
            have hbase :
                0 ≤ 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i := by
              linarith [tensor_lambda_nonneg (I := I) (M := M) i]
            calc
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : ℝ) * (c i) ^ 2 =
                  (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ k *
                    (c i) ^ 2 := by
                      unfold Tensor.SobolevScale.tensorSobolevWeight
                      rw [Real.rpow_natCast]
              _ ≤ Λ ^ k * (c i) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ hbase hi_lt.le k) (sq_nonneg _)
          _ = Λ ^ k * ∑ i ∈ F, (c i) ^ 2 := by
            rw [Finset.mul_sum]
      have hmain : S ^ 2 ≤ C ^ 2 * (Λ ^ k * S) :=
        hpoint_sq.trans
          (mul_le_mul_of_nonneg_left hnorm (sq_nonneg C))
      have hsmall : S ≤ C ^ 2 * Λ ^ k := by
        by_cases hS0 : S = 0
        · rw [hS0]
          exact mul_nonneg (sq_nonneg C)
            (pow_nonneg (le_trans zero_le_one hΛ.le) k)
        · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
          nlinarith
      have hpow : Λ ^ k ≤ Λ ^ (2 * k) :=
        pow_le_pow_right₀ hΛ.le (by omega)
      rw [hkernel]
      exact hsmall.trans
        (mul_le_mul_of_nonneg_left hpow (sq_nonneg C))
    · have hcount : count Λ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hi_lt :
            1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i < Λ := by
          simpa only [count, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi
        exact (not_lt_of_ge
          (by linarith [tensor_lambda_nonneg (I := I) (M := M) i])) hi_lt
      have hpow : 0 ≤ Λ ^ (2 * k) := by
        rw [mul_comm 2 k, pow_mul]
        positivity
      rw [hcount]
      simpa only [diagonalKernel, Finset.sum_empty] using
        (mul_nonneg (sq_nonneg C) hpow)

omit [BoundarylessManifold I M] in
theorem scalar_eigen_tail
    (g : SmoothRiemannianMetric I M) :
    Intrinsic.MetricRealization.Reconstruction.EigenvalueTailSummable (I := I) (M := M) g 0 0 := by
  obtain ⟨q, B, hB, count, hmem, hkernel⟩ :=
    scalar_diag_le (I := I) (M := M) g
  exact eigenvalueTailSummable_of_countingBound (I := I) (M := M) g 0 0
    (eigenvalueCountingBound_of_pointwiseDiagonalKernelBound
      (I := I) (M := M) g 0 0 q B hB count hmem hkernel)

end DifferentialGeometry.Analysis.Spectral
