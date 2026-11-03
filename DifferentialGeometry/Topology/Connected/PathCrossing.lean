module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem exists_mem_Ioo_of_isOpen_union_compl {X : Type*} [TopologicalSpace X] {U V S : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hunion : U ∪ V = Sᶜ)
    {a b : ℝ} (hab : a ≤ b) {gamma : ℝ → X} (hgamma : ContinuousOn gamma (Icc a b))
    (ha : gamma a ∈ U) (hb : gamma b ∈ V) :
    ∃ t ∈ Ioo a b, gamma t ∈ S := by
  have hhit : ∃ t ∈ Icc a b, gamma t ∈ S := by
    by_contra! havoid
    have hsub : gamma '' Icc a b ⊆ Sᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact havoid t ht
    have hsub' : gamma '' Icc a b ⊆ U ∪ V := by
      simpa only [hunion] using hsub
    rcases (isPreconnected_Icc.image gamma hgamma).subset_or_subset hU hV hdisj hsub' with
      h | h
    · exact Set.disjoint_left.mp hdisj (h ⟨b, ⟨hab, le_rfl⟩, rfl⟩) hb
    · exact Set.disjoint_left.mp hdisj ha (h ⟨a, ⟨le_rfl, hab⟩, rfl⟩)
  obtain ⟨t, ht, hS⟩ := hhit
  have hUsub : U ⊆ Sᶜ := by
    rw [← hunion]
    exact subset_union_left
  have hVsub : V ⊆ Sᶜ := by
    rw [← hunion]
    exact subset_union_right
  have hta : t ≠ a := by
    intro heq
    exact (hUsub (heq ▸ ha)) hS
  have htb : t ≠ b := by
    intro heq
    exact (hVsub (heq ▸ hb)) hS
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩, hS⟩

end DifferentialGeometry.Topology
