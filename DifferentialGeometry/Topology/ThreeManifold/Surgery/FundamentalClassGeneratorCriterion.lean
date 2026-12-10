module

public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassExistenceReduction
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
public import DifferentialGeometry.Topology.Homology.FundamentalClass

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery


universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

theorem nonempty_tangentOrientationSection_sphereThree :
    Nonempty (DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection SphereThree) :=
  ⟨DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofManifoldOrientation (sphereOrientation 3 (by decide))⟩

end DifferentialGeometry.Topology.ThreeManifold.Surgery
