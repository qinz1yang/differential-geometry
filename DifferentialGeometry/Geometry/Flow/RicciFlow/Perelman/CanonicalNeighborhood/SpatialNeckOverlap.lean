module

public import DifferentialGeometry.Geometry.Neck.SpatialRegionBall
public import DifferentialGeometry.Geometry.Neck.CrossSectionGraph
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Geometry.Neck.SpatialOverlap

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric ThreeSpaceModel M}
  {eps : ℝ} {x y : M}

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
