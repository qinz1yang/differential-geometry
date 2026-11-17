module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
variable {a c : Real}

theorem exists_abs_bound_on_compact_slab (F : Real → M → Real)
    (hF : ContinuousOn (fun p : Real × M => F p.1 p.2) (Icc a c ×ˢ (univ : Set M))) :
    ∃ C : Real, 0 ≤ C ∧ ∀ t ∈ Icc a c, ∀ x : M, |F t x| ≤ C := by
  have hK : IsCompact (Icc a c ×ˢ (univ : Set M)) :=
    isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun p : Real × M => |F p.1 p.2|) hF.abs
  refine ⟨max C 0, le_max_right _ _, fun t ht x => ?_⟩
  exact (hC ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)

theorem exists_bound_on_compact_slab (F : Real → M → Real)
    (hF : ContinuousOn (fun p : Real × M => F p.1 p.2) (Icc a c ×ˢ (univ : Set M))) :
    ∃ C : Real, 0 ≤ C ∧ ∀ t ∈ Ioo a c, ∀ x : M, F t x ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_bound_on_compact_slab (M := M) F hF
  exact ⟨C, hC0, fun t ht x =>
    (abs_le.mp (hC t (Ioo_subset_Icc_self ht) x)).2⟩

variable {H : Type*} [TopologicalSpace H] [T2Space H]

theorem isClosed_iUnion_of_isCompact {ι : Type*} [Finite ι] {pc : ι → Set H}
    (hcpt : ∀ i, IsCompact (pc i)) (s : Set ι) :
    IsClosed (⋃ j ∈ s, pc j) :=
  (Set.toFinite s).isClosed_biUnion fun j _ => (hcpt j).isClosed

end DifferentialGeometry.Topology
