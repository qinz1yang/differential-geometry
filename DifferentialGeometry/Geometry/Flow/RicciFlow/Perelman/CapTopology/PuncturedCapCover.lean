module

public import DifferentialGeometry.Topology.ThreeManifold.SphericalCappingBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CapTopology.PuncturedCapIncidence

@[expose] public section

noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

end DifferentialGeometry.Topology.SphericalCapping
