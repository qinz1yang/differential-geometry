module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
public import DifferentialGeometry.Analysis.Spectral.HilbertScale.SpectralComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedSobolevNorm

@[expose] public section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M)

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_iterRawConnLap_l2NormSq_le_spectral
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    {j k : ℕ} (hjk : j ≤ k) :
    ‖SmoothCcTensor.toL2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j
          (finiteEigenCombo (I := I) (M := M) g F c))‖ ^ 2 ≤
      ‖finiteEigenComboHs (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ ^ 2 := by
  rw [finiteEigenCombo_iteratedRawConnectionLaplacian_l2NormSq_eq_sum
    (I := I) (M := M) g F c j,
    finiteEigenCombo_spectral_normSq (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)]
  simp only [Real.rpow_natCast]
  exact sum_spectralWeight_le_sum_top
    (fun i => TensorEigenIdx.lambda (I := I) (M := M) i)
    (fun i => tensor_lambda_nonneg (I := I) (M := M) i) F c hjk

omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_iterRawConnLap_l2Norm_le_spectral
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    {j k : ℕ} (hjk : j ≤ k) :
    ‖SmoothCcTensor.toL2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j
          (finiteEigenCombo (I := I) (M := M) g F c))‖ ≤
      ‖finiteEigenComboHs (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ := by
  have h_sq := finiteEigenCombo_iterRawConnLap_l2NormSq_le_spectral
    (I := I) (M := M) g F c hjk
  exact le_of_sq_le_sq h_sq (norm_nonneg _)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem finiteEigenComboHs_norm_eq_sqrt_spectral
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (k : ℕ) :
    ‖finiteEigenComboHs (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ =
      Real.sqrt
        (∑ i ∈ F,
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((2 * k : ℕ) : ℝ) *
            (c i) ^ 2) := by
  have h_sq := finiteEigenCombo_spectral_normSq (I := I) (M := M) g F c
    ((2 * k : ℕ) : ℝ)
  rw [← h_sq, Real.sqrt_sq (norm_nonneg _)]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem eigenSpan_pouHs_le_spectral_of_elliptic
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (k : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (h_elliptic :
      (tensorPouSobolevHsNorm (I := I) (M := M) g k
          (finiteEigenCombo (I := I) (M := M) g F c)).toReal ≤
        C * ∑ j ∈ Finset.range (k + 1),
          ‖SmoothCcTensor.toL2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j
              (finiteEigenCombo (I := I) (M := M) g F c))‖) :
    (tensorPouSobolevHsNorm (I := I) (M := M) g k
        (finiteEigenCombo (I := I) (M := M) g F c)).toReal ≤
      (C * (k + 1)) * ‖finiteEigenComboHs (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ := by
  classical
  let c' : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    fun i => if i ∈ F then c i else 0
  have hc' : (Function.support c').Finite := by
    refine Set.Finite.subset F.finite_toSet ?_
    intro i hi
    by_contra hiF
    have hzero : c' i = 0 := by
      simp only [c']
      exact ite_eq_right hiF
    exact hi hzero
  have hcombo : finiteEigenCombo (I := I) (M := M) g F c' =
      finiteEigenCombo (I := I) (M := M) g F c := by
    rw [finiteEigenCombo_eq, finiteEigenCombo_eq]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp [c', hi]
  have hnorm : ∀ j : ℕ,
      Real.sqrt (∑' i, (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
        (c' i) ^ 2) =
        ‖finiteEigenComboHs (I := I) (M := M) g F c ((2 * j : ℕ) : ℝ)‖ := by
    intro j
    rw [finiteEigenComboHs_norm_eq_sqrt_spectral]
    congr 1
    rw [tsum_eq_sum (s := F) (f := fun i =>
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) * (c' i) ^ 2) ?_]
    · simp only [Real.rpow_natCast]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp [c', hi]
    · intro i hi
      have hzero : c' i = 0 := by simp [c', hi]
      simp [hzero]
  have hN :
      (tensorPouSobolevHsNorm (I := I) (M := M) g k
          (finiteEigenCombo (I := I) (M := M) g F c')).toReal ≤
        C * ∑ j ∈ Finset.range (k + 1),
          Real.sqrt (∑' i, (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
            (2 * j) * (c' i) ^ 2) := by
    rw [hcombo]
    calc (tensorPouSobolevHsNorm (I := I) (M := M) g k
          (finiteEigenCombo (I := I) (M := M) g F c)).toReal
        ≤ C * ∑ j ∈ Finset.range (k + 1),
            ‖SmoothCcTensor.toL2
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j
                (finiteEigenCombo (I := I) (M := M) g F c))‖ := h_elliptic
      _ ≤ C * ∑ j ∈ Finset.range (k + 1),
            ‖finiteEigenComboHs (I := I) (M := M) g F c ((2 * j : ℕ) : ℝ)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact finiteEigenCombo_iterRawConnLap_l2Norm_le_spectral
            (I := I) (M := M) g F c (j := j) (k := j) le_rfl
      _ = C * ∑ j ∈ Finset.range (k + 1),
            Real.sqrt (∑' i, (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
              (2 * j) * (c' i) ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← hnorm j]
  have hmain := norm_le_spectral_of_le_sum_iterates
    (fun i => TensorEigenIdx.lambda (I := I) (M := M) i)
    (fun i => tensor_lambda_nonneg (I := I) (M := M) i)
    (fun c' => (tensorPouSobolevHsNorm (I := I) (M := M) g k
      (finiteEigenCombo (I := I) (M := M) g F c')).toReal)
    C hC k c' hc' hN
  rw [hcombo] at hmain
  rw [hnorm k] at hmain
  exact hmain



end Spectral
end Analysis
end DifferentialGeometry

end
