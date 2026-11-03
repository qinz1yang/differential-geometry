module

public import Batteries.Tactic.OpenPrivate
public import Mathlib.Basic.Rel
public import Mathlib.Geometry.Manifold.Notation

@[expose] public section

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff
open Set

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

end DifferentialGeometry.Topology
