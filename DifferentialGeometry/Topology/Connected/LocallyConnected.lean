module

public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_open_preconnected_subset {Y : Type*} [TopologicalSpace Y]
    [LocallyConnectedSpace Y] {S : Set Y} {c : Y} (hc : c ∈ interior S) :
    ∃ V : Set Y, IsOpen V ∧ c ∈ V ∧ IsPreconnected V ∧ V ⊆ S :=
  ⟨connectedComponentIn (interior S) c, isOpen_interior.connectedComponentIn,
    mem_connectedComponentIn hc, isPreconnected_connectedComponentIn,
    (connectedComponentIn_subset _ _).trans interior_subset⟩

end DifferentialGeometry.Topology
