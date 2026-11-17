module

public import DifferentialGeometry.Geometry.Curvature.ConformalScalarPlane
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionComplexNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ConformalCoefficient

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T3Space X]

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T3Space X]

end DifferentialGeometry.Geometry

end
