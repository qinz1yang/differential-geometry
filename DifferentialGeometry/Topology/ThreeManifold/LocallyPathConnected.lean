module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import DifferentialGeometry.Topology.Homotopy.LoopModel

@[expose] public section

noncomputable section

universe u

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

namespace LocallyPathConnectedSpace

scoped instance instLocallyPathConnectedSpace : LocallyPathConnectedSpace M :=
  ChartedSpace.locallyPathConnectedSpace ThreeSpace M

end LocallyPathConnectedSpace
