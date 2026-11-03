module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.Manifold

theorem locallyPathConnectedSpace_of_modelWithCorners
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] : LocallyPathConnectedSpace M := by
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace H := I.isClosedEmbedding.isEmbedding.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H M

end DifferentialGeometry.Topology.Manifold
