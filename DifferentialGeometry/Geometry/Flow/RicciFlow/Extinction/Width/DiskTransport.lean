module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.Comparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.PlateauBridge
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskTransport

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.Extinction.Width
open Surgery.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [T2Space Q] [T2Space A]


end DifferentialGeometry.RicciFlow.Extinction.Width
