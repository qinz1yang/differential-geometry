module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.PartitionOfUnityNormComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section

open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
omit [BoundarylessManifold I M] in
theorem ccSpectralEmbed_eigenvectorSmooth_norm_sq
    (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    ‖ccSpectralEmbed (I := I) (M := M) g σ
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i)‖ ^ 2 =
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ := by
  classical
  rw [ccSpectralEmbed_norm_sq_eq_tsum]
  have hcoeff : ∀ j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2,
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        (SmoothCcTensor.toL2 (eigenvectorSmooth (I := I) (M := M) g 0 2 i)) j =
      (if j = i then (1 : ℝ) else 0) := by
    intro j
    have hk := tensorL2Coeff_ofCompact_eigenSmooth (I := I) (M := M) g j i
    rw [← hk]
    congr 1
  simp_rw [hcoeff]
  rw [tsum_congr (fun j => by
    rw [show (if j = i then (1 : ℝ) else 0) ^ 2 = (if j = i then (1 : ℝ) else 0) by
      split <;> simp, mul_ite, mul_one, mul_zero])]
  rw [tsum_ite_eq i]

open scoped Classical in
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth eigenvectorSmooth_toL2) in
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum (tensorResolventHilbertEigenbasisSigma tensorResolventHilbertEigenbasisSigma_apply) in
omit [BoundarylessManifold I M] in
private theorem eigen_coeff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 s) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
        (SmoothCcTensor.toL2
          (eigenvectorSmooth (I := I) (M := M) g 0 s i)) j =
      (if j = i then (1 : ℝ) else 0) := by
  classical
  set hcompact := tensorResolventL2_isCompactOperator
    (I := I) (M := M) g 0 s with hcompact_def
  set b := tensorResolventHilbertEigenbasisSigma
    (I := I) (M := M) hcompact with hb_def
  have hbi :
      SmoothCcTensor.toL2
          (eigenvectorSmooth (I := I) (M := M) g 0 s i) = b i := by
    rw [SmoothCcTensor.toL2_apply,
      eigenvectorSmooth_toL2 (I := I) (M := M) g 0 s i,
      hb_def, tensorResolventHilbertEigenbasisSigma_apply]
  rw [hcompact_def, Tensor.SobolevScale.tensorL2Coeff_eq_inner, hbi]
  have horth := b.orthonormal
  rw [orthonormal_iff_ite] at horth
  exact horth j i

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
omit [BoundarylessManifold I M] in
theorem ccEigen_norm_sq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 s) :
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s σ
        (eigenvectorSmooth (I := I) (M := M) g 0 s i)‖ ^ 2 =
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ := by
  classical
  rw [TensorHilbert.CovariantJet.ccToHs_norm_sq]
  have hcoeff : ∀ j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 s,
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
          (SmoothCcTensor.toL2
            (eigenvectorSmooth (I := I) (M := M) g 0 s i)) j =
        (if j = i then (1 : ℝ) else 0) :=
    eigen_coeff (I := I) (M := M) g s i
  simp_rw [hcoeff]
  rw [tsum_congr (fun j => by
    rw [show (if j = i then (1 : ℝ) else 0) ^ 2 =
        (if j = i then (1 : ℝ) else 0) by
      split <;> simp, mul_ite, mul_one, mul_zero])]
  rw [tsum_ite_eq i]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
omit [BoundarylessManifold I M] in
private theorem eigen_cc_norm
    (g : SmoothRiemannianMetric I M) (s k : ℕ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 s) :
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s
        ((2 * (2 * k) : ℕ) : ℝ)
        (eigenvectorSmooth (I := I) (M := M) g 0 s i)‖ =
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) := by
  have hsq := ccEigen_norm_sq (I := I) (M := M) g s
    ((2 * (2 * k) : ℕ) : ℝ) i
  have hbase_nn :
      (0 : ℝ) ≤ 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i := by
    have := tensor_lambda_nonneg (I := I) (M := M) i
    linarith
  have hw :
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
          ((2 * (2 * k) : ℕ) : ℝ) =
        ((1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k)) ^ 2 := by
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rw [show ((2 * (2 * k) : ℕ) : ℝ) =
        ((2 * k : ℕ) : ℝ) * 2 by push_cast; ring,
      Real.rpow_mul hbase_nn, Real.rpow_natCast, Real.rpow_two]
  rw [hw] at hsq
  have hpow_nn :
      (0 : ℝ) ≤ (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) :=
    pow_nonneg hbase_nn _
  nlinarith [norm_nonneg
    (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s
      ((2 * (2 * k) : ℕ) : ℝ)
      (eigenvectorSmooth (I := I) (M := M) g 0 s i))]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
theorem eigen_toHs_le
    (g : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 s,
        ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := s) (2 * k)
            (eigenvectorSmooth (I := I) (M := M) g 0 s i)‖ ≤
          C * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) := by
  classical
  obtain ⟨Crev, hCrev_nn, hrev⟩ :=
    exists_toHs_norm_le_iteratedCovGrad_tensorL2Norm_sum
      (I := I) (M := M) g 0 s (2 * k)
  obtain ⟨Cjet, hCjet_nn, hjet⟩ :=
    TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g s (2 * (2 * k))
  refine ⟨Crev * Cjet, mul_nonneg hCrev_nn hCjet_nn, fun i => ?_⟩
  set ei := eigenvectorSmooth (I := I) (M := M) g 0 s i with hei_def
  have hrev_i := hrev ei
  have hjet_i := hjet ei
  have hsum_eq :
      (∑ j ∈ Finset.range (2 * (2 * k) + 1),
          Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (s + j)
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s j ei).toFun) =
        ∑ j ∈ Finset.range (2 * (2 * k) + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s j ei‖ := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (SmoothCcTensor.norm_def (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s j ei)).symm
  rw [eigen_cc_norm (I := I) (M := M) g s k i] at hjet_i
  calc
    ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := s) (2 * k) ei‖
        ≤ Crev * ∑ j ∈ Finset.range (2 * (2 * k) + 1),
            Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (s + j)
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s j ei).toFun := hrev_i
    _ = Crev * ∑ j ∈ Finset.range (2 * (2 * k) + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 s j ei‖ := by rw [hsum_eq]
    _ ≤ Crev *
          (Cjet * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left hjet_i hCrev_nn
    _ = (Crev * Cjet) *
          (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) := by ring

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
theorem eigenvectorSmooth_toHs_norm_le_lambda_pow
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2,
        ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (2 * k)
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i)‖ ≤
          C * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) := by
  classical
  obtain ⟨C, hC_nn, hbridge⟩ :=
    tensorPouSobolevHsNorm_le_ccSpectralEmbed (I := I) (M := M) g (2 * k)
  refine ⟨C, hC_nn, fun i => ?_⟩
  set ei := eigenvectorSmooth (I := I) (M := M) g 0 2 i with hei_def
  rw [tensorPouSobolevHilbert_norm_eq (I := I) (M := M) g (2 * k) ei]
  refine le_trans (hbridge ei) ?_
  have hspec : ‖ccSpectralEmbed (I := I) (M := M) g ((2 * (2 * k) : ℕ) : ℝ) ei‖ =
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) := by
    have hsq := ccSpectralEmbed_eigenvectorSmooth_norm_sq (I := I) (M := M) g
      ((2 * (2 * k) : ℕ) : ℝ) i
    have hbase_nn : (0 : ℝ) ≤ 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i := by
      have := tensor_lambda_nonneg (I := I) (M := M) i; linarith
    have hw : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((2 * (2 * k) : ℕ) : ℝ) =
        ((1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k)) ^ 2 := by
      unfold Tensor.SobolevScale.tensorSobolevWeight
      rw [show ((2 * (2 * k) : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) * 2 by push_cast; ring,
        Real.rpow_mul hbase_nn, Real.rpow_natCast, Real.rpow_two]
    rw [hw] at hsq
    have hnn_pow : (0 : ℝ) ≤ (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) :=
      pow_nonneg hbase_nn _
    nlinarith [norm_nonneg (ccSpectralEmbed (I := I) (M := M) g ((2 * (2 * k) : ℕ) : ℝ) ei),
      hsq, hnn_pow]
  rw [hspec]

end Spectral
end Analysis
end DifferentialGeometry
