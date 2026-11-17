module

public import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegmentRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornRadialNeighborhood
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRayRegularity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
section Local
variable {W : Type u} [TopologicalSpace W] [T2Space W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]
end Local

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

end DifferentialGeometry.Geometry.Neck.FiniteHorn
