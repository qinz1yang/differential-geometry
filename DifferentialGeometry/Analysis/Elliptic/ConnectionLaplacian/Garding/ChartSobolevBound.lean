module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.AllOrder

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.Pairing
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_Ccross_for_secondCovGrad
    (g : SmoothRiemannianMetric I M) :
    ∃ Ccross : ℝ, 0 ≤ Ccross ∧
      ∀ T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2,
        - tensorL2Inner (I := I) (M := M) g 0 (2 + 1)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (2 + 1)
                  (covGrad (I := I) (M := M) g 0 2 T) -
                covGrad (I := I) (M := M) g 0 2
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T)).toFun
              (covGrad (I := I) (M := M) g 0 2 T).toFun ≤
          Ccross *
            (tensorL2Norm (I := I) (M := M) g 0 (2 + 1)
                (covGrad (I := I) (M := M) g 0 2 T).toFun ^ 2 +
              tensorL2Norm (I := I) (M := M) g 0 2 T.toFun *
                tensorL2Norm (I := I) (M := M) g 0 (2 + 1)
                  (covGrad (I := I) (M := M) g 0 2 T).toFun) :=
  exists_integrated_curvatureCrossBound (I := I) (M := M) g 2

theorem exists_secondCovGrad_l2NormSq_le_rawConnLap
    (g : SmoothRiemannianMetric I M) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2,
        tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
            (covGrad (I := I) (M := M) g 0 3
              (covGrad (I := I) (M := M) g 0 2 T)).toFun ^ 2 ≤
          Cg *
            (tensorL2Norm (I := I) (M := M) g 0 2
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun ^ 2 +
              tensorL2Norm (I := I) (M := M) g 0 2 T.toFun ^ 2) := by
  obtain ⟨Ccross, hCcross, hcross⟩ := exists_Ccross_for_secondCovGrad (I := I) (M := M) g
  refine ⟨2 + 2 * Ccross, by positivity, fun T => ?_⟩
  exact secondCovGrad_l2NormSq_le_of_cross_bound (I := I) (M := M) g 2 T Ccross hCcross (hcross T)

private lemma le_sqrt_mul_add_of_sq_le (a x y z : ℝ)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ^ 2 ≤ a * (y ^ 2 + z ^ 2)) :
    x ≤ Real.sqrt a * (y + z) := by
  have hsqrt : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hkey : x ^ 2 ≤ (Real.sqrt a * (y + z)) ^ 2 := by
    rw [mul_pow, hsqrt]
    have hcross : 0 ≤ 2 * (y * z) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcross ha]
  exact le_of_sq_le_sq hkey (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hy hz))

theorem exists_secondCovGrad_l2Norm_le_rawConnLap_add_self
    (g : SmoothRiemannianMetric I M) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2,
        tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
            (covGrad (I := I) (M := M) g 0 3
              (covGrad (I := I) (M := M) g 0 2 T)).toFun ≤
          Cg *
            (tensorL2Norm (I := I) (M := M) g 0 2
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun +
              tensorL2Norm (I := I) (M := M) g 0 2 T.toFun) := by
  obtain ⟨Cg, hCg, hbound⟩ := exists_secondCovGrad_l2NormSq_le_rawConnLap (I := I) (M := M) g
  refine ⟨Real.sqrt Cg, Real.sqrt_nonneg _, fun T => ?_⟩
  set nHess : ℝ := tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
    (covGrad (I := I) (M := M) g 0 3 (covGrad (I := I) (M := M) g 0 2 T)).toFun with hnHess_def
  set nLap : ℝ := tensorL2Norm (I := I) (M := M) g 0 2
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun with hnLap_def
  set nT : ℝ := tensorL2Norm (I := I) (M := M) g 0 2 T.toFun with hnT_def
  have hnLap_nn : 0 ≤ nLap := tensorL2Norm_nonneg (I := I) (M := M) g 0 2 _
  have hnT_nn : 0 ≤ nT := tensorL2Norm_nonneg (I := I) (M := M) g 0 2 _
  have hsq : nHess ^ 2 ≤ Cg * (nLap ^ 2 + nT ^ 2) := hbound T
  exact le_sqrt_mul_add_of_sq_le Cg nHess nLap nT hCg hnLap_nn hnT_nn hsq

theorem exists_tensorPouSobolevHsNorm_one_le_sum_rawConnLapIter
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2,
        (tensorPouSobolevHsNorm (I := I) (M := M) g 1 T).toReal ≤
          C * ∑ j ∈ Finset.range (1 + 1),
            ‖Integration.L2.SmoothSections.SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖ :=
  exists_tensorPouSobolevHsNorm_k_le_sum_rawConnLapIter (I := I) (M := M) g 2 1

theorem exists_tensorPouSobolevHsNorm_one_le_rawConnLap_add_self
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2,
        (tensorPouSobolevHsNorm (I := I) (M := M) g 1 T).toReal ≤
          C * (‖Integration.L2.SmoothSections.SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T)‖ +
            ‖Integration.L2.SmoothSections.SmoothCcTensor.toL2 T‖) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_tensorPouSobolevHsNorm_one_le_sum_rawConnLapIter (I := I) (M := M) g
  refine ⟨C, hC, fun T => ?_⟩
  have hsum :
      (∑ j ∈ Finset.range (1 + 1),
        ‖Integration.L2.SmoothSections.SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖) =
      ‖Integration.L2.SmoothSections.SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T)‖ +
        ‖Integration.L2.SmoothSections.SmoothCcTensor.toL2 T‖ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero (I := I) (M := M) g 0 2 T,
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_one (I := I) (M := M) g 0 2 T]
    ring
  have h := hbound T
  rw [hsum] at h
  exact h

end Elliptic
end Analysis
end DifferentialGeometry

end
