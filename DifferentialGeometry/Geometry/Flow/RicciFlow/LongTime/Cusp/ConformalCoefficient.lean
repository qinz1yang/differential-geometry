module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.NormStabilityRadiusBound
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricCoefficient
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

end DifferentialGeometry.RicciFlow.LongTime
