module

public import DifferentialGeometry.Geometry.Neck.SpatialBarrierCollar
public import DifferentialGeometry.Geometry.Neck.FiniteDisjointBarriers
public import DifferentialGeometry.Geometry.Neck.SpatialHalfCollarSeparation
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.HalfCollarRetraction

@[expose] public section
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {p : M}

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
