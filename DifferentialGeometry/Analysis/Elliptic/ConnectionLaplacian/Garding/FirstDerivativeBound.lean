import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTwoTensor.Basic
import DifferentialGeometry.Analysis.Integration.L2.Pairing.CauchySchwarz
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Integrability
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Lowering
import DifferentialGeometry.Analysis.InnerProductSpace.CauchySchwarz

open DifferentialGeometry.Analysis.Elliptic

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
lemma tensorL2Norm_sq_toFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) :
    tensorL2Norm (I := I) (M := M) g r s S.toFun ^ 2 =
      tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun := by
  rw [tensorL2Norm_def]
  exact Real.sq_sqrt (tensorL2Inner_nonneg (I := I) (M := M) g r s S.toFun)

lemma tensorL2Inner_covGrad_self_eq_neg_rawConnLap_inner
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    tensorL2Inner (I := I) (M := M) g 0 (2 + 1)
        (covGrad (I := I) (M := M) g 0 2 T).toFun
        (covGrad (I := I) (M := M) g 0 2 T).toFun =
      - tensorL2Inner (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T).toFun T.toFun :=
  tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_covariantTensor
    (I := I) (M := M) g 2 T T

theorem covGrad_l2NormSq_le_rawConnLap_mul_self
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    tensorL2Norm (I := I) (M := M) g 0 (2 + 1)
        (covGrad (I := I) (M := M) g 0 2 T).toFun ^ 2 ≤
      tensorL2Norm (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T).toFun *
        tensorL2Norm (I := I) (M := M) g 0 2 T.toFun := by
  have hgreen :
      ‖(covGrad (I := I) (M := M) g 0 2 T)‖ ^ 2 =
        -inner ℝ (rawTensorConnLapSmooth (I := I) g 0 2 T) T := by
    rw [SmoothCcTensor.norm_def, SmoothCcTensor.inner_def]
    rw [tensorL2Norm_sq_toFun (I := I) (M := M) g 0 (2 + 1)
      (covGrad (I := I) (M := M) g 0 2 T)]
    exact tensorL2Inner_covGrad_self_eq_neg_rawConnLap_inner (I := I) (M := M) g T
  have h :=
    @DifferentialGeometry.Analysis.InnerProductSpace.norm_sq_le_norm_mul_norm_of_inner_eq_neg
      (SmoothCcTensor g 0 (2 + 1))
      (DifferentialGeometry.Integral.L2.instSeminormedAddCommGroup)
      (DifferentialGeometry.Integral.L2.instInnerProductSpace)
      (SmoothCcTensor g 0 2)
      (DifferentialGeometry.Integral.L2.instSeminormedAddCommGroup)
      (DifferentialGeometry.Integral.L2.instInnerProductSpace)
      (covGrad (I := I) (M := M) g 0 2 T) T
      (rawTensorConnLapSmooth (I := I) g 0 2 T) hgreen
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    SmoothCcTensor.norm_def] at h
  exact h

theorem covGrad_l2Norm_le_geomMean
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    tensorL2Norm (I := I) (M := M) g 0 (2 + 1)
        (covGrad (I := I) (M := M) g 0 2 T).toFun ≤
      Real.sqrt
        (tensorL2Norm (I := I) (M := M) g 0 2
            (rawTensorConnLapSmooth (I := I) g 0 2 T).toFun *
          tensorL2Norm (I := I) (M := M) g 0 2 T.toFun) := by
  have hsq := covGrad_l2NormSq_le_rawConnLap_mul_self (I := I) (M := M) g T
  have hnn : 0 ≤ tensorL2Norm (I := I) (M := M) g 0 (2 + 1)
      (covGrad (I := I) (M := M) g 0 2 T).toFun :=
    tensorL2Norm_nonneg (I := I) (M := M) g 0 (2 + 1) _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

end Elliptic
end Analysis
end DifferentialGeometry

end
