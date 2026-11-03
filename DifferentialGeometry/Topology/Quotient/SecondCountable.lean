module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Topology TopologicalSpace

namespace DifferentialGeometry.Topology

universe u v

namespace IsClosedMap

theorem secondCountableTopology {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology X] {f : X → Y}
    (hf : IsClosedMap f) (hcont : Continuous f) (hsurj : Function.Surjective f)
    (hfib : ∀ y, IsCompact (f ⁻¹' {y})) : SecondCountableTopology Y := by
  classical
  let B : Set (Set X) := countableBasis X
  let U : Finset B → Set X := fun s => ⋃ t ∈ s, (t : Set X)
  let V : Finset B → Set Y := fun s => (f '' (U s)ᶜ)ᶜ
  have hU : ∀ s : Finset B, IsOpen (U s) := by
    intro s
    exact isOpen_biUnion fun t _ => isOpen_of_mem_countableBasis t.property
  have hV : ∀ s : Finset B, IsOpen (V s) := by
    intro s
    exact (hf (U s)ᶜ (hU s).isClosed_compl).isOpen_compl
  refine (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).secondCountableTopology
    (Set.countable_range V)
  · rintro A ⟨s, rfl⟩
    exact hV s
  · intro y A hy hA
    let K : Set X := f ⁻¹' {y}
    have hK : IsCompact K := hfib y
    have hpoint : ∀ x : K, ∃ b : B, (x : X) ∈ (b : Set X) ∧
        (b : Set X) ⊆ f ⁻¹' A := by
      intro x
      have hxA : (x : X) ∈ f ⁻¹' A := by
        change f (x : X) ∈ A
        rw [show f (x : X) = y from x.property]
        exact hy
      obtain ⟨v, hv, hxv, hvu⟩ :=
        (isBasis_countableBasis X).exists_subset_of_mem_open hxA (hA.preimage hcont)
      exact ⟨⟨v, hv⟩, hxv, hvu⟩
    let b : K → B := fun x => (hpoint x).choose
    have hb : ∀ x : K, (x : X) ∈ (b x : Set X) ∧ (b x : Set X) ⊆ f ⁻¹' A :=
      fun x => (hpoint x).choose_spec
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => (b x : Set X))
      (fun x => isOpen_of_mem_countableBasis (b x).property) (by
        intro x hxK
        exact mem_iUnion.mpr ⟨⟨x, hxK⟩, (hb ⟨x, hxK⟩).1⟩)
    let t : Finset B := s.image b
    have hKU : K ⊆ U t := by
      intro x hxK
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hs hxK)
      exact mem_iUnion₂.mpr ⟨b z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, hxz⟩
    have hUA : U t ⊆ f ⁻¹' A := by
      intro x hxU
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hxU
      obtain ⟨y', hy', hyz⟩ := Finset.mem_image.mp hz
      rw [← hyz] at hxz
      exact (hb y').2 hxz
    refine ⟨V t, mem_range_self t, ?_, ?_⟩
    · rintro ⟨x, hx, hxq⟩
      exact hx (hKU (by simpa [K] using hxq))
    · intro y' hy'
      obtain ⟨x, rfl⟩ := hsurj y'
      apply hUA
      by_contra hx
      exact hy' ⟨x, hx, rfl⟩

end IsClosedMap

theorem secondCountableTopology_quotient_of_isClosed_rel {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [SecondCountableTopology X] {r : Setoid X}
    (hr : IsClosed {p : X × X | r p.1 p.2}) : SecondCountableTopology (Quotient r) := by
  let q : X → Quotient r := Quotient.mk'
  have hclosed : IsClosedMap q := by
    intro C hC
    rw [← (isQuotientMap_quotient_mk' (s := r)).isCoinducing.isClosed_preimage]
    have hset : q ⁻¹' (q '' C) =
        Prod.snd '' ({p : X × X | r p.1 p.2} ∩ C ×ˢ univ) := by
      ext x
      constructor
      · rintro ⟨c, hc, hcx⟩
        exact ⟨(c, x), ⟨(Quotient.eq' (s₁ := r)).mp hcx, hc, trivial⟩, rfl⟩
      · rintro ⟨⟨c, y⟩, ⟨hrc, hc, -⟩, hy⟩
        change r c y at hrc
        have hy' : y = x := hy
        rw [hy'] at hrc
        exact ⟨c, hc, Quotient.sound' hrc⟩
    rw [hset]
    exact ((hr.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed
  have hclass : ∀ a : X, IsClosed {x : X | r x a} := by
    intro a
    have h : IsClosed ({p : X × X | r p.1 p.2} ∩ (univ ×ˢ {a})) :=
      hr.inter (isClosed_univ.prod isClosed_singleton)
    have hpre : (fun x : X => (x, a)) ⁻¹'
        ({p : X × X | r p.1 p.2} ∩ (univ ×ˢ {a})) = {x : X | r x a} := by
      ext x
      simp
    rw [← hpre]
    exact h.preimage (continuous_id.prodMk continuous_const)
  have hfib : ∀ y, IsCompact (q ⁻¹' {y}) := by
    intro y
    induction y using Quotient.inductionOn with
    | h a =>
      convert (hclass a).isCompact using 1
      ext x
      exact Quotient.eq'
  exact IsClosedMap.secondCountableTopology hclosed continuous_quotient_mk'
    Quotient.mk'_surjective hfib

end DifferentialGeometry.Topology
