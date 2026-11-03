module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Covering.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

namespace IsCoveringMap

theorem exists_compact_lift_of_locallyCompact {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [LocallyCompactSpace E] [T2Space E] [T2Space X]
    [Nonempty E] {p : E → X} (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    {K : Set X} (hK : IsCompact K) :
    ∃ F : Set E, IsCompact F ∧ F.Nonempty ∧ K ⊆ p '' F := by
  classical
  choose e he using hsurj
  choose C hC hCnhds using fun x : X => exists_compact_mem_nhds (e x)
  obtain ⟨t, -, hcov⟩ := hK.elim_nhds_subcover (fun x => p '' interior (C x)) (by
    intro x _
    exact (hp.isLocalHomeomorph.isOpenMap _ isOpen_interior).mem_nhds
      ⟨e x, mem_interior_iff_mem_nhds.mpr (hCnhds x), he x⟩)
  let f0 : E := Classical.choice (inferInstance : Nonempty E)
  refine ⟨insert f0 (⋃ x ∈ t, C x), ?_, insert_nonempty f0 _, ?_⟩
  · exact (t.finite_toSet.isCompact_biUnion fun x _ => hC x).insert f0
  · intro y hy
    obtain ⟨x, hxt, z, hz, hzy⟩ := mem_iUnion₂.mp (hcov hy)
    exact ⟨z, Or.inr (mem_iUnion₂.mpr ⟨x, hxt, interior_subset hz⟩), hzy⟩

end IsCoveringMap

end DifferentialGeometry.Topology
