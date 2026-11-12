module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem sigmaCompactSpace_of_isProperMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace Y] {f : X → Y} (hf : IsProperMap f) : SigmaCompactSpace X :=
  ⟨⟨fun n => f ⁻¹' compactCovering Y n,
    fun n => hf.isCompact_preimage (isCompact_compactCovering Y n), by
      rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩

end DifferentialGeometry.Topology
