module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.FiniteOrderSmoothing
public import DifferentialGeometry.Geometry.Comparison.Distance.GradientEstimate

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian Bundle.ContMDiffRiemannianMetric

namespace DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

end DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
