import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.FirstDerivativeBound
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Basic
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

lemma covGrad_two_l2Inner_self_eq_neg_rawConnLap_three_inner
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) :
    tensorL2Inner (I := I) (M := M) g 0 (3 + 1)
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀)).toFun
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀)).toFun =
      - tensorL2Inner (I := I) (M := M) g 0 3
          (rawTensorConnLapSmooth (I := I) g 0 3
            (covGrad (I := I) (M := M) g 0 2 T₀)).toFun
          (covGrad (I := I) (M := M) g 0 2 T₀).toFun :=
  tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_three (I := I) (M := M) g
    (covGrad (I := I) (M := M) g 0 2 T₀)
    (covGrad (I := I) (M := M) g 0 2 T₀)

theorem secondCovGrad_l2NormSq_le_rawConnLap_three_mul_covGrad
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) :
    tensorL2Norm (I := I) (M := M) g 0 (3 + 1)
        (covGrad (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀)).toFun ^ 2 ≤
      tensorL2Norm (I := I) (M := M) g 0 3
          (rawTensorConnLapSmooth (I := I) g 0 3
            (covGrad (I := I) (M := M) g 0 2 T₀)).toFun *
        tensorL2Norm (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀).toFun := by
  let S : SmoothCcTensor g 0 3 := covGrad (I := I) (M := M) g 0 2 T₀
  have hgreen :
      ‖(covGrad (I := I) (M := M) g 0 3 S)‖ ^ 2 =
        -inner ℝ (rawTensorConnLapSmooth (I := I) g 0 3 S) S := by
    rw [SmoothCcTensor.norm_def, SmoothCcTensor.inner_def]
    rw [tensorL2Norm_sq_toFun (I := I) (M := M) g 0 (3 + 1)
      (covGrad (I := I) (M := M) g 0 3 S)]
    exact covGrad_two_l2Inner_self_eq_neg_rawConnLap_three_inner (I := I) (M := M) g T₀
  have h :=
    @DifferentialGeometry.Analysis.InnerProductSpace.norm_sq_le_norm_mul_norm_of_inner_eq_neg
      (SmoothCcTensor g 0 (3 + 1))
      (DifferentialGeometry.Integral.L2.instSeminormedAddCommGroup)
      (DifferentialGeometry.Integral.L2.instInnerProductSpace)
      (SmoothCcTensor g 0 3)
      (DifferentialGeometry.Integral.L2.instSeminormedAddCommGroup)
      (DifferentialGeometry.Integral.L2.instInnerProductSpace)
      (covGrad (I := I) (M := M) g 0 3 S) S
      (rawTensorConnLapSmooth (I := I) g 0 3 S) hgreen
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    SmoothCcTensor.norm_def] at h
  exact h

theorem covGrad_rawConnLap_l2Inner_covGrad_eq_neg_rawConnLap_normSq
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) :
    tensorL2Inner (I := I) (M := M) g 0 (2 + 1)
        (covGrad (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T₀)).toFun
        (covGrad (I := I) (M := M) g 0 2 T₀).toFun =
      - tensorL2Norm (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T₀).toFun ^ 2 := by
  let ΔT₀ : SmoothCcTensor g 0 2 := rawTensorConnLapSmooth (I := I) g 0 2 T₀
  exact (tensorL2Inner_symm (I := I) (M := M) g 0 (2 + 1)
    (covGrad (I := I) (M := M) g 0 2 ΔT₀).toFun
    (covGrad (I := I) (M := M) g 0 2 T₀).toFun).trans
    ((tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_covariantTensor
      (I := I) (M := M) g 2 T₀ ΔT₀).trans
      (congrArg Neg.neg (tensorL2Norm_sq_toFun (I := I) (M := M) g 0 2 ΔT₀).symm))

end Elliptic
end Analysis
end DifferentialGeometry

end
