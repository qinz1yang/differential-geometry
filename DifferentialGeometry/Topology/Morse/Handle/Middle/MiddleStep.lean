module

public import DifferentialGeometry.Topology.FiniteSet
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Diffeology.Basic

@[expose] public section

open Set Filter

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

end DifferentialGeometry.Topology
