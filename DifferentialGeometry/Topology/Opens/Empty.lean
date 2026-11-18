module

public import Mathlib.Topology.Sets.Opens

@[expose] public section

namespace TopologicalSpace.Opens

instance isEmpty_bot {X : Type*} [TopologicalSpace X] :
    IsEmpty (⊥ : TopologicalSpace.Opens X) :=
  Set.isEmpty_coe_sort.mpr rfl

end TopologicalSpace.Opens
