import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.PointwiseFlowDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.Evaluation.HighRegularity

open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private theorem weight_sum_high
    (g : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : 2 * Module.finrank ℝ E + 4 + (weylSobolevExp (E := E) + 1) ≤ a)
    (x : M) (v w : TangentSpace I x) :
    Summable (fun i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0
      2 =>
      tensorSobolevWeight (I := I) (M := M) i (a : ℝ) *
        (eigenBilinScalar (I := I) g x v w i *
          (tensorSobolevWeight (I := I) (M := M) i (a : ℝ))⁻¹) ^ 2) := by
  exact summable_eigenBilinScalar_sq_mul_tensorSobolevWeight_inv (I := I) (M := M) g a ha x v w

private theorem eval_hasSum_high
    (g : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : 2 * Module.finrank ℝ E + 4 + (weylSobolevExp (E := E) + 1) ≤ a)
    (T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    HasSum
      (fun i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 2 =>
        tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 T) i *
          eigenBilinScalar (I := I) g x v w i)
      (ccTensorBilinSymm (I := I) g T x v w) := by
  exact hasSum_tensorL2Coeff_mul_eigenBilinScalar_of_sobolev (I := I) (M := M) g a ha T x v w

end DifferentialGeometry.RicciFlow
