module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CapTopology.CutBandCapCapture
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.Manifold.BallCharts.Frontier

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]
  (T : TubeSystem M)

end DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem
