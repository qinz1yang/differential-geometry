module

public import DifferentialGeometry.Analysis.Multilinear.Curry.FiniteNorm
public import DifferentialGeometry.Geometry.TensorField.Mixed.CovariantTwoTensor

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace MetricRealization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def ccTensorModel (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  Tensor0SSpace.toModel
    (ccTensorMultilinear (I := I) g T x : Tensor0SSpace 2 I x)

def smoothCcTensorBilinForm (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel E).symm (ccTensorModel (I := I) g T x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilin_apply (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) g T x v w =
      ccTensorModel (I := I) g T x ![v, w] :=
  DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel_symm_apply E (ccTensorModel (I := I) g T x) v w

end DifferentialGeometry.Analysis.Spectral.MetricRealization

end
