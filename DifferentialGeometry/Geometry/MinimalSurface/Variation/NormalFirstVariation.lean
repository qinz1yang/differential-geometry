module

public import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped ContDiff Manifold Topology BigOperators

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

end DifferentialGeometry.Geometry
