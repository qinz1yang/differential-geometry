module

public import Mathlib.Topology.Connected.Clopen

@[expose] public section

namespace DifferentialGeometry

theorem surjective_of_isOpenMap_of_compact_of_preconnected
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [PreconnectedSpace Y] [T2Space Y]
    {f : X → Y} (hf : IsOpenMap f) (hc : Continuous f)
    (hne : (Set.range f).Nonempty) : Function.Surjective f := by
  have hrange : Set.range f = Set.univ :=
    IsClopen.eq_univ ⟨(isCompact_range hc).isClosed, hf.isOpen_range⟩ hne
  exact Set.range_eq_univ.mp hrange

end DifferentialGeometry
