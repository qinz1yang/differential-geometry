module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.FiniteLocalApproximation
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FirstVariation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Topology ContDiff Manifold NNReal

namespace DifferentialGeometry.Geometry.Comparison.DistanceSmoothing


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

end DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
