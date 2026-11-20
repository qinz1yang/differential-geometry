module

public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Iterated
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant

public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry
namespace RicciFlow
namespace IntrinsicSpectral
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]
  [sigmaCompactSpace : SigmaCompactSpace M]

structure LowerScaleActionCoefficients
    (g : SmoothRiemannianMetric I M) where
  zeroOrderCoefficient : SmoothCcTensor g 2 2
  firstOrderCoefficient : SmoothCcTensor g 3 2
  secondOrderCoefficient : SmoothCcTensor g 4 2

@[expose] noncomputable def LowerScaleActionCoefficients.firstOrderAction
    {g : SmoothRiemannianMetric I M} (A : LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  operatorFieldApply (I := I) (M := M) g 2 2 A.zeroOrderCoefficient W +
    operatorFieldApply (I := I) (M := M) g 3 2 A.firstOrderCoefficient
      (iteratedCovGrad (I := I) g 0 2 1 W)

@[expose] noncomputable def LowerScaleActionCoefficients.secondOrderAction
    {g : SmoothRiemannianMetric I M} (A : LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  operatorFieldApply (I := I) (M := M) g 4 2 A.secondOrderCoefficient
    (iteratedCovGrad (I := I) g 0 2 2 W)

end IntrinsicSpectral
end RicciFlow
end DifferentialGeometry
