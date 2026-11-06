module

public import DifferentialGeometry.Geometry.MinimalSurface.Approximation

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Manifold Bundle Metric
open scoped ContDiff Topology NNReal ENNReal Manifold Bundle

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]



end DifferentialGeometry.Geometry
