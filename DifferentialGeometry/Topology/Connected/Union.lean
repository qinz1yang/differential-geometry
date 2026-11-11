module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Constructions

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem connectedSpace_of_union_of_connected {X U V : Type*} [TopologicalSpace X]
    [TopologicalSpace U] [TopologicalSpace V] [ConnectedSpace U] [ConnectedSpace V]
    (f : U → X) (g : V → X) (hf : Continuous f) (hg : Continuous g)
    (hcover : range f ∪ range g = univ)
    (hne : (range f ∩ range g).Nonempty) : ConnectedSpace X := by
  rw [connectedSpace_iff_univ, ← hcover]
  exact IsConnected.union hne (isConnected_range hf) (isConnected_range hg)

end DifferentialGeometry.Topology
