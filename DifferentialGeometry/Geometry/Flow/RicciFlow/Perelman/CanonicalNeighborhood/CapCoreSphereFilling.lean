module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
public import DifferentialGeometry.Topology.ThreeManifold.SphereFilling
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallSource
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapSphereFilling
public import DifferentialGeometry.Topology.ThreeManifold.SphereInsideBall

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

end DifferentialGeometry.Geometry.Neck
