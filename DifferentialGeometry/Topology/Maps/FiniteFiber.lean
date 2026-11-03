module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Basic

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem finite_fiber_of_compact_of_locally_finite_fiber_off
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T1Space Y] {f : X → Y} (hf : Continuous f) {B : Set X} (_hB : IsClosed B)
    (hBsingleton : ∀ y, (f ⁻¹' {y} ∩ B).Nonempty → (f ⁻¹' {y}).Subsingleton)
    (hlocal : ∀ x ∈ (Bᶜ : Set X), ∃ U ∈ 𝓝 x, ∀ y, (U ∩ f ⁻¹' {y}).Finite) :
    ∀ y, (f ⁻¹' {y}).Finite := by
  intro y
  by_cases hmeet : (f ⁻¹' {y} ∩ B).Nonempty
  · exact (hBsingleton y hmeet).finite
  · have hsub : f ⁻¹' {y} ⊆ (Bᶜ : Set X) := by
      intro z hz
      by_contra hzB
      exact hmeet ⟨z, hz, by simpa using hzB⟩
    have hlocal' : ∀ x : (Bᶜ : Set X), ∃ U ∈ 𝓝 (x : X), ∀ y,
        (U ∩ f ⁻¹' {y}).Finite := fun x => hlocal x x.property
    choose U hUne hUfin using hlocal'
    choose O hOsub hOopen hxO using fun x : (Bᶜ : Set X) => mem_nhds_iff.1 (hUne x)
    have hcover : f ⁻¹' {y} ⊆ ⋃ x : (Bᶜ : Set X), O x := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hsub hz⟩, by simpa using hxO ⟨z, hsub hz⟩⟩
    have hK : IsCompact (f ⁻¹' {y}) :=
      (isClosed_singleton.preimage hf).isCompact
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hOopen hcover
    have hfin : (⋃ x ∈ (t : Set (Bᶜ : Set X)), O x ∩ f ⁻¹' {y}).Finite :=
      t.finite_toSet.biUnion fun x _ => (hUfin x y).subset (by
        intro z hz
        exact ⟨hOsub x hz.1, hz.2⟩)
    refine hfin.subset ?_
    intro z hz
    obtain ⟨x, hxt, hzO⟩ := mem_iUnion₂.mp (ht hz)
    exact mem_iUnion₂.mpr ⟨x, hxt, hzO, hz⟩

end DifferentialGeometry.Topology
