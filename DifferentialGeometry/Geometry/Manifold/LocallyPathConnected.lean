module

public import DifferentialGeometry.Topology.Manifold.WorldBridges
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSelectedManifolds

@[expose] public section

noncomputable section

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.ThreeManifold.Surgery

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

namespace LocallyPathConnectedSpace

scoped instance instLocallyPathConnectedSpace : LocallyPathConnectedSpace M :=
  originalModel_locallyPathConnected ThreeModel finrank_threeSpace_eq_three

end LocallyPathConnectedSpace
