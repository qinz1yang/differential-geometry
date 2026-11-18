module

public import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.Finite.LocalizedDistanceSmoothing
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.ChartMetric
public import DifferentialGeometry.Analysis.InnerProductSpace.ChordAngle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open Bundle.ContMDiffRiemannianMetric

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

end DifferentialGeometry.Geometry.Collapse
