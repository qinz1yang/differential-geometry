module

public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea
public import DifferentialGeometry.Geometry.Measure.Area.LeastAreaContinuity
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Topology ContinuousMap Function
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.Extinction.Width

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] in
theorem diskBoundary_eq_topologicalDiskBoundary (θ : Surgery.Topology.Circle) :
    (DifferentialGeometry.Topology.diskBoundary θ : Disk) = diskBoundary θ := rfl

end DifferentialGeometry.RicciFlow.Extinction.Width
