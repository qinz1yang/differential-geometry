module

public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassExistenceReduction
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
public import DifferentialGeometry.Topology.Homology.FundamentalClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

theorem nonempty_tangentOrientationSection_sphereThree :
    Nonempty (TangentOrientationSection SphereThree) :=
  ⟨TangentOrientationSection.ofManifoldOrientation (sphereOrientation 3 (by decide))⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
