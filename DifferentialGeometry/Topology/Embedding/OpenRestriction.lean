module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Constructions

@[expose] public section

namespace Topology

theorem IsEmbedding.isOpenEmbedding_restrict_of_isOpen_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {U : Set X}
    (hopen : IsOpen (f '' U)) :
    IsOpenEmbedding (fun x : U => f x) :=
  ⟨hf.comp IsEmbedding.subtypeVal, (Set.image_eq_range f U) ▸ hopen⟩

end Topology
