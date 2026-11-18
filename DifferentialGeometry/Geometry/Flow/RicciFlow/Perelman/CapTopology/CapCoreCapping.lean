module

public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
public import DifferentialGeometry.Geometry.Neck.ProjectivePresentation
public import DifferentialGeometry.Topology.Manifold.ClosedBall.Extension
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreBallReplacement
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCappingBridge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

open Set _root_.Metric

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
local instance CapCoreCapping.cellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
private local instance cellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

end DifferentialGeometry.Topology.SphericalCapping
