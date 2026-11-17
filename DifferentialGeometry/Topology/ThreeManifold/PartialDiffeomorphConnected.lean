module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Connected
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section


noncomputable section

open Set Topology TopologicalSpace
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry

universe u

theorem PartialDiffeomorph.image_connectedComponent_of_subset_source {M N : Type u}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] [T2Space N]
    (e : _root_.PartialDiffeomorph Topology.Manifold.ThreeSpaceModel
      Topology.Manifold.ThreeSpaceModel M N ∞)
    {x : M} (h : connectedComponent x ⊆ e.source) :
    (e : M → N) '' connectedComponent x = connectedComponent (e x) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ThreeSpace M
  exact OpenPartialHomeomorph.image_connectedComponent e.toOpenPartialHomeomorph
    isClosed_connectedComponent.isCompact h

end DifferentialGeometry
