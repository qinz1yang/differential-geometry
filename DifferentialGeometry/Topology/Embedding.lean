module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

open Set

theorem isEmbedding_domRestrict_interior_of_continuousOn_injOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {C : Set X} (hC : IsCompact C) {h : X → Y} (hcont : ContinuousOn h C)
    (hinj : InjOn h C) : Topology.IsEmbedding ((interior C).domRestrict h) := by
  have hCemb : Topology.IsEmbedding (C.domRestrict h) := by
    let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
    exact (hcont.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).isEmbedding
  simpa only [Set.domRestrict_eq, Function.comp_def] using
    hCemb.comp (Topology.IsEmbedding.inclusion (interior_subset : interior C ⊆ C))
