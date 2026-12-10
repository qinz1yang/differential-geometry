module

public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.Families

universe u

open DifferentialGeometry.Geometry.Curvature

def InitialScalarBarrier {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (c : ℝ) : Prop :=
  ∀ x : M, -3 / (2 * c) ≤ metricScalarAt g x

end DifferentialGeometry.RicciFlow.Extinction.Families
