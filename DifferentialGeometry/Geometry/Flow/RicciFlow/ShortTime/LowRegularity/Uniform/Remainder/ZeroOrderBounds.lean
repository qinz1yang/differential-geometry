module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.DenseCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.Class
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNorm
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.VolumeComparison
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformPathBounds
public import DifferentialGeometry.Geometry.Connection.Laplacian.Iterates
public import DifferentialGeometry.Geometry.Comparison.Volume.VolumeNaturality

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Remainder

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Metric.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem deTurckRemainderOnLowerState_zero_eq_deTurckRHS (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ} (hR : 0 < R)
    (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal)) :
    deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩ =
      smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
        (DeTurckRicci.RHS.deTurckRHSSection (I := I) g_bg g₀) := by
  classical
  have hmem : (⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩ :
      lowerState (I := I) (M := M) g₀ 1 R) ∈ smoothCore (I := I) (M := M) g₀ R :=
    zero_mem_smoothCore (I := I) (M := M) g₀ hR.le
  have hrep : smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2)
      (coreRep (I := I) (M := M) g₀
        (⟨⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩, hmem⟩ :
          smoothCore (I := I) (M := M) g₀ R)) = 0 := by
    rw [coreRep_spec]
  have hsymm : smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2)
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
        (coreRep (I := I) (M := M) g₀
          (⟨⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩, hmem⟩ :
            smoothCore (I := I) (M := M) g₀ R))) =
      smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2)
        (0 : SmoothCcTensor g₀ 0 2) := by
    rw [smoothCcToTensorHs_zero]
    have hle := norm_smoothCcToTensorHs_ccTensor02Symm_le (I := I) (M := M) g₀
      (((1 : ℕ) : ℝ) + 2)
      (coreRep (I := I) (M := M) g₀
        (⟨⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩, hmem⟩ :
          smoothCore (I := I) (M := M) g₀ R))
    rw [hrep, norm_zero] at hle
    exact norm_le_zero_iff.mp hle
  have hb0 : gFibreOpBound (I := I) (M := M) g₀
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ := by
    refine hreal (0 : SmoothCcTensor g₀ 0 2) ?_
    rw [smoothCcToTensorHs_zero, norm_zero]
    exact hR.le
  calc deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩
      = deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal
          ⟨⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩, hmem⟩ :=
        (smoothCore_dense (I := I) (M := M) g₀ hR).extend_eq hcore
          ⟨⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩, hmem⟩
    _ = deTurckSmoothN (I := I) (M := M) g₀ g_bg 1
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
            (coreRep (I := I) (M := M) g₀
              ⟨⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩, hmem⟩)) hδ
          (hreal _ (coreSymm_h2 (I := I) (M := M) g₀
            ⟨⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩, hmem⟩)) := rfl
    _ = deTurckSmoothN (I := I) (M := M) g₀ g_bg 1
          (0 : SmoothCcTensor g₀ 0 2) hδ hb0 :=
        deTurckSmoothRemainderTensorHs_eq_of_smoothCcToTensorHs_eq (I := I) (M := M) g₀ g_bg 1 _ _ hδ _ hδ hb0 hsymm
    _ = smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
          (DeTurckRicci.RHS.deTurckRHSSection (I := I) g_bg g₀) :=
        deTurckSmoothN_zero (I := I) (M := M) g₀ g_bg 1 hδ hb0

omit [BoundarylessManifold I M] in
private theorem hsOne_sq (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) S‖ ^ 2 =
      ‖S‖ ^ 2 + ‖CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S‖ ^ 2 := by
  classical
  have hsum0 :
      Summable (fun m :
          Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
            (I := I) (M := M) g₀ 0 2 =>
        (TensorEigenIdx.lambda
            (I := I) (M := M) m) ^ 0 *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
            (SmoothCcTensor.toL2 S) m) ^ 2) := by
    simpa only [pow_zero, one_mul, Tensor.SobolevScale.tensorSobolevWeight_zero, TensorHilbert.CovariantJet.ccTensorToHs_coeff] using
      (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (0 : ℝ) S).weighted_summable
  have hsum1 :
      Summable (fun m :
          Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
            (I := I) (M := M) g₀ 0 2 =>
        (TensorEigenIdx.lambda
            (I := I) (M := M) m) ^ 1 *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
            (SmoothCcTensor.toL2 S) m) ^ 2) := by
    have hfull :=
      (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) S).weighted_summable
    refine Summable.of_nonneg_of_le ?_ ?_ hfull
    · intro m
      have hlam : (0 : ℝ) ≤
          TensorEigenIdx.lambda
            (I := I) (M := M) m :=
        tensor_lambda_nonneg (I := I) (M := M) m
      positivity
    · intro m
      have hlam : (0 : ℝ) ≤
          TensorEigenIdx.lambda
            (I := I) (M := M) m :=
        tensor_lambda_nonneg (I := I) (M := M) m
      have hle :
          TensorEigenIdx.lambda
              (I := I) (M := M) m ≤
            1 +
              TensorEigenIdx.lambda
                (I := I) (M := M) m := by
        linarith
      have hweight :
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m (1 : ℝ) =
            1 +
              TensorEigenIdx.lambda
                (I := I) (M := M) m := by
        unfold Tensor.SobolevScale.tensorSobolevWeight
        rw [Real.rpow_one]
      rw [pow_one, hweight, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  rw [Nat.cast_one]
  rw [← norm_ccHs_eq_smoothHs (I := I) (M := M) g₀ (1 : ℝ) S,
    TensorHilbert.CovariantJet.ccToHs_norm_sq]
  calc
    ∑' m :
        Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g₀ 0 2,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) m (1 : ℝ) *
        (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
          (SmoothCcTensor.toL2 S) m) ^ 2 =
        ∑' m, (
          (TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ 0 *
              (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                (SmoothCcTensor.toL2 S) m) ^ 2 +
            (TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ 1 *
              (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                (SmoothCcTensor.toL2 S) m) ^ 2) := by
          refine tsum_congr (fun m => ?_)
          unfold Tensor.SobolevScale.tensorSobolevWeight
          rw [Real.rpow_one]
          ring
    _ =
        (∑' m,
          (TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ 0 *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
              (SmoothCcTensor.toL2 S) m) ^ 2) +
        ∑' m,
          (TensorEigenIdx.lambda
              (I := I) (M := M) m) ^ 1 *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
              (SmoothCcTensor.toL2 S) m) ^ 2 :=
      Summable.tsum_add hsum0 hsum1
    _ = ‖S‖ ^ 2 + ‖CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S‖ ^ 2 := by
      rw [← TensorHilbert.CovariantJet.rawIter_tsum (I := I) (M := M) g₀ 2 0 S,
        ← TensorHilbert.CovariantJet.covIter_tsum (I := I) (M := M) g₀ 2 0 S,
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, SmoothCcTensor.norm_toL2]

def zeroStateRemainderBound (Ksup Λ volBase : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt 2 * (2 * (Ksup * Real.sqrt (Real.sqrt (Λ ^ n) * volBase)))

omit [BoundarylessManifold I M] in
theorem staticN_h1_le (gBase g₀ : SmoothRiemannianMetric I M)
    {Λ Ksup : ℝ} (hKsup : 0 ≤ Ksup)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hsup : ∀ j : ℕ, j ≤ 1 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)).toSection x) ≤ Ksup ^ 2) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
        (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)‖ ≤
      zeroStateRemainderBound Ksup Λ
        ((riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ)
        (Module.finrank ℝ E) := by
  classical
  have hvol₀nn : 0 ≤ (riemannianVolumeMeasure (I := I) (M := M) g₀).real Set.univ :=
    ENNReal.toReal_nonneg
  let S := DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀
  have hjet_sq := hsOne_sq (I := I) (M := M) g₀ S
  have hcross : 0 ≤ ‖S‖ * ‖CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hjet0 :
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) S‖ ≤
        ‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S‖ := by
    apply le_of_sq_le_sq
    · rw [hjet_sq]
      nlinarith
    · positivity
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hjet :
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) S‖ ≤
        Real.sqrt 2 * ∑ j ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j S‖ := by
    calc
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) S‖ ≤
          ‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S‖ := hjet0
      _ = 1 * (‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S‖) := by ring
      _ ≤ Real.sqrt 2 *
          (‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 S‖) :=
        mul_le_mul_of_nonneg_right hsqrt (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = Real.sqrt 2 * ∑ j ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j S‖ := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ, Nat.add_zero]
  have hterm : ∀ j ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)‖ ≤
        Ksup * Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g₀).real Set.univ) := by
    intro j hj
    have hj1 : j ≤ 1 := by
      have hj2 : j < 2 := Finset.mem_range.mp hj
      omega
    exact DifferentialGeometry.Analysis.Integration.L2.Tensor.tensorL2Norm_le_of_fibreNormSq_le
      (I := I) (M := M) (S := CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
        (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)) hKsup (hsup j hj1)
  have hsum : ∑ j ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)‖ ≤
        2 * (Ksup *
          Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g₀).real Set.univ)) := by
    calc ∑ j ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)‖ ≤
          ∑ _j ∈ Finset.range 2, Ksup *
            Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g₀).real Set.univ) :=
          Finset.sum_le_sum hterm
      _ = 2 * (Ksup *
          Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g₀).real Set.univ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have hvolle := volReal_cross_le (I := I) (M := M) gBase g₀ hEq
  have hsqrtvol :
      Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g₀).real Set.univ) ≤
      Real.sqrt (Real.sqrt (Λ ^ Module.finrank ℝ E) *
        (riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ) :=
    Real.sqrt_le_sqrt hvolle
  have hchain : 2 * (Ksup *
        Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g₀).real Set.univ)) ≤
      2 * (Ksup * Real.sqrt (Real.sqrt (Λ ^ Module.finrank ℝ E) *
        (riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrtvol hKsup
    linarith
  calc ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
        (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)‖ ≤
      Real.sqrt 2 * ∑ j ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)‖ := hjet
    _ ≤ Real.sqrt 2 * (2 * (Ksup *
        Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g₀).real Set.univ))) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg 2)
    _ ≤ Real.sqrt 2 * (2 * (Ksup * Real.sqrt (Real.sqrt (Λ ^ Module.finrank ℝ E) *
        (riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ))) :=
        mul_le_mul_of_nonneg_left hchain (Real.sqrt_nonneg 2)
    _ = zeroStateRemainderBound Ksup Λ
        ((riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ)
        (Module.finrank ℝ E) := rfl

theorem zero_state_remainder_uniform_bound (gBase g₀ : SmoothRiemannianMetric I M) {R δ : ℝ} (hR : 0 < R)
    (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ gBase hδ hreal))
    {Λ Ksup : ℝ} (hKsup : 0 ≤ Ksup)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hsup : ∀ j : ℕ, j ≤ 1 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)).toSection x) ≤ Ksup ^ 2) :
    ‖deTurckRemainderOnLowerState (I := I) (M := M) g₀ gBase hR hδ hreal
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩‖ ≤
      zeroStateRemainderBound Ksup Λ
        ((riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ)
        (Module.finrank ℝ E) := by
  rw [deTurckRemainderOnLowerState_zero_eq_deTurckRHS (I := I) (M := M) g₀ gBase hR hδ hreal hcore]
  exact staticN_h1_le (I := I) (M := M) gBase g₀ hKsup hEq hsup

theorem bounded_deTurck_remainder_zero_uniform_bound (gBase g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B1 ρ P : ℝ} (hδ : δ < 1) (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1) (hρ : 0 < ρ)
    (hP : 0 < P)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ P →
        gFibreOpBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ gBase hδ
      (Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ) hP.le hreal)))
    {Λ Ksup : ℝ} (hKsup : 0 ≤ Ksup)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hsup : ∀ j : ℕ, j ≤ 1 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (DeTurckRicci.RHS.deTurckRHSSection (I := I) gBase g₀)).toSection x) ≤ Ksup ^ 2) :
    ‖Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ gBase hδ hCtop hB1 hρ hP hreal
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1
          (Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le⟩‖ ≤
      zeroStateRemainderBound Ksup Λ
        ((riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ)
        (Module.finrank ℝ E) :=
  zero_state_remainder_uniform_bound (I := I) (M := M) gBase g₀ (Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP) hδ
    (Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ) hP.le hreal)
    hcore hKsup hEq hsup

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Remainder

end
