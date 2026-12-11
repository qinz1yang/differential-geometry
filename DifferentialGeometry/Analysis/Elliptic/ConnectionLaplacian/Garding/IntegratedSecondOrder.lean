module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Weitzenbock.IntegratedCovariantTensor

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.Pairing
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [BoundarylessManifold I M] in
lemma tensorL2Inner_covGrad_self_eq_neg_rawConnLap_inner_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g 0 s) :
    tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s S).toFun
        (covGrad (I := I) (M := M) g 0 s S).toFun =
      - tensorL2Inner (I := I) (M := M) g 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S).toFun S.toFun :=
  tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_covariantTensor (I := I) (M := M) g s S S

omit [BoundarylessManifold I M] in
theorem covGrad_l2NormSq_le_rawConnLap_mul_self_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g 0 s) :
    tensorL2Norm (I := I) (M := M) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s S).toFun ^ 2 ≤
      tensorL2Norm (I := I) (M := M) g 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S).toFun *
        tensorL2Norm (I := I) (M := M) g 0 s S.toFun := by
  have hgreen :
      ‖(covGrad (I := I) (M := M) g 0 s S)‖ ^ 2 =
        -inner ℝ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S) S := by
    rw [Integration.L2.SmoothSections.SmoothCcTensor.norm_def, Integration.L2.SmoothSections.SmoothCcTensor.inner_def]
    rw [tensorL2Norm_sq_toFun (I := I) (M := M) g 0 (s + 1)
      (covGrad (I := I) (M := M) g 0 s S)]
    exact tensorL2Inner_covGrad_self_eq_neg_rawConnLap_inner_covariantTensor
      (I := I) (M := M) g s S
  have h :=
    @DifferentialGeometry.Analysis.InnerProductSpace.norm_sq_le_norm_mul_norm_of_inner_eq_neg
      (Integration.L2.SmoothSections.SmoothCcTensor g 0 (s + 1))
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.instSeminormedAddCommGroup)
      (Integration.L2.SmoothSections.SmoothCcTensor g 0 s)
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.instSeminormedAddCommGroup)
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.instInnerProductSpace)
      (covGrad (I := I) (M := M) g 0 s S) S
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S) hgreen
  rw [Integration.L2.SmoothSections.SmoothCcTensor.norm_def, Integration.L2.SmoothSections.SmoothCcTensor.norm_def,
    Integration.L2.SmoothSections.SmoothCcTensor.norm_def] at h
  exact h

omit [BoundarylessManifold I M] in
theorem secondCovGrad_l2NormSq_le_of_cross_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g 0 s)
    (Ccross : ℝ) (hCcross : 0 ≤ Ccross)
    (hcross :
      -tensorL2Inner (I := I) (M := M) g 0 (s + 1)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1)
                (covGrad (I := I) (M := M) g 0 s S) -
              covGrad (I := I) (M := M) g 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)).toFun
            (covGrad (I := I) (M := M) g 0 s S).toFun ≤
        Ccross *
          (tensorL2Norm (I := I) (M := M) g 0 (s + 1)
              (covGrad (I := I) (M := M) g 0 s S).toFun ^ 2 +
            tensorL2Norm (I := I) (M := M) g 0 s S.toFun *
              tensorL2Norm (I := I) (M := M) g 0 (s + 1)
                (covGrad (I := I) (M := M) g 0 s S).toFun)) :
    tensorL2Norm (I := I) (M := M) g 0 (s + 1 + 1)
        (covGrad (I := I) (M := M) g 0 (s + 1)
          (covGrad (I := I) (M := M) g 0 s S)).toFun ^ 2 ≤
      (2 + 2 * Ccross) *
        (tensorL2Norm (I := I) (M := M) g 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S).toFun ^ 2 +
          tensorL2Norm (I := I) (M := M) g 0 s S.toFun ^ 2) := by
  classical
  set nHess : ℝ := tensorL2Norm (I := I) (M := M) g 0 (s + 1 + 1)
    (covGrad (I := I) (M := M) g 0 (s + 1)
      (covGrad (I := I) (M := M) g 0 s S)).toFun with hnHess_def
  set nGrad : ℝ := tensorL2Norm (I := I) (M := M) g 0 (s + 1)
    (covGrad (I := I) (M := M) g 0 s S).toFun with hnGrad_def
  set nLap : ℝ := tensorL2Norm (I := I) (M := M) g 0 s
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S).toFun with hnLap_def
  set nS : ℝ := tensorL2Norm (I := I) (M := M) g 0 s S.toFun with hnS_def
  have : 0 ≤ nGrad := tensorL2Norm_nonneg (I := I) (M := M) g 0 (s + 1) _
  have : 0 ≤ nLap := tensorL2Norm_nonneg (I := I) (M := M) g 0 s _
  have : 0 ≤ nS := tensorL2Norm_nonneg (I := I) (M := M) g 0 s _
  have hweitz :
      nHess ^ 2 =
        nLap ^ 2 -
          tensorL2Inner (I := I) (M := M) g 0 (s + 1)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1)
                (covGrad (I := I) (M := M) g 0 s S) -
              covGrad (I := I) (M := M) g 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)).toFun
            (covGrad (I := I) (M := M) g 0 s S).toFun := by
    rw [hnHess_def, hnLap_def]
    exact weitzenbock_integrated_covGrad_l2_normSq (I := I) (M := M) g s S
  have horder1 : nGrad ^ 2 ≤ nLap * nS := by
    rw [hnGrad_def, hnLap_def, hnS_def]
    exact covGrad_l2NormSq_le_rawConnLap_mul_self_covariantTensor (I := I) (M := M) g s S
  have hstep1 : nHess ^ 2 ≤ nLap ^ 2 + Ccross * (nGrad ^ 2 + nS * nGrad) := by
    have hcross' :
        - tensorL2Inner (I := I) (M := M) g 0 (s + 1)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1)
                  (covGrad (I := I) (M := M) g 0 s S) -
                covGrad (I := I) (M := M) g 0 s
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)).toFun
              (covGrad (I := I) (M := M) g 0 s S).toFun ≤
          Ccross * (nGrad ^ 2 + nS * nGrad) := by
      rw [hnGrad_def, hnS_def]; exact hcross
    rw [hweitz]
    linarith [hcross']
  have hyoung_ls : nLap * nS ≤ (nLap ^ 2 + nS ^ 2) / 2 := by
    nlinarith [sq_nonneg (nLap - nS)]
  have hyoung_sg : nS * nGrad ≤ (nS ^ 2 + nGrad ^ 2) / 2 := by
    nlinarith [sq_nonneg (nS - nGrad)]
  have hbracket : nGrad ^ 2 + nS * nGrad ≤ 2 * (nLap ^ 2 + nS ^ 2) := by
    have h1 : nGrad ^ 2 ≤ (nLap ^ 2 + nS ^ 2) / 2 := le_trans horder1 hyoung_ls
    have h2 : nS * nGrad ≤ (nS ^ 2 + nGrad ^ 2) / 2 := hyoung_sg
    have h3 : nGrad ^ 2 ≤ (nLap ^ 2 + nS ^ 2) / 2 := h1
    nlinarith [h1, h2, h3]
  have hkey : Ccross * (nGrad ^ 2 + nS * nGrad) ≤ Ccross * (2 * (nLap ^ 2 + nS ^ 2)) :=
    mul_le_mul_of_nonneg_left hbracket hCcross
  have hnLapSq_nn : 0 ≤ nLap ^ 2 := sq_nonneg _
  have hnSSq_nn : 0 ≤ nS ^ 2 := sq_nonneg _
  calc nHess ^ 2
      ≤ nLap ^ 2 + Ccross * (nGrad ^ 2 + nS * nGrad) := hstep1
    _ ≤ nLap ^ 2 + Ccross * (2 * (nLap ^ 2 + nS ^ 2)) := by linarith [hkey]
    _ ≤ (2 + 2 * Ccross) * (nLap ^ 2 + nS ^ 2) := by nlinarith [hnLapSq_nn, hnSSq_nn]

end Elliptic
end Analysis
end DifferentialGeometry

end
