module

public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.FaceFunctions
public import DifferentialGeometry.Topology.Ehresmann.SideBoundaryInterval
public import DifferentialGeometry.Topology.Manifold.Corner
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
