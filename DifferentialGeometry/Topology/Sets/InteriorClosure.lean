module

public import Mathlib.Topology.Closure

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

open Set

theorem image_subset_interior_closure {D X : Type*} [TopologicalSpace D] (ι : D → X)
    {C D' : Set D} (hCD : C ⊆ D') (hD' : IsOpen D') :
    ι '' C ⊆ ι '' interior (closure D') :=
  image_mono (hCD.trans (interior_maximal subset_closure hD'))

end DifferentialGeometry.Topology
