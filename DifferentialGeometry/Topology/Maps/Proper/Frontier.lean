module

public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

set_option autoImplicit false

open Set Filter Topology

namespace DifferentialGeometry.Topology

theorem relFrontier_image_subset_frontier
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set X} {B : Set Y}
    (himg : f '' U = B)
    (hproper : IsProperMap (fun p : U =>
      (⟨f p, by rw [← himg]; exact mem_image_of_mem f p.2⟩ : B)))
    {M : Set X} (hM : IsClosed M)
    (hsat : ∀ p ∈ U, ∀ q ∈ U, f q = f p → p ∈ M → q ∈ M) :
    f '' (M ∩ U) \ Subtype.val '' interior
      (Subtype.val ⁻¹' (f '' (M ∩ U)) : Set B) ⊆ f '' (frontier M ∩ U) := by
  let g : U → B := fun p =>
    ⟨f p, by rw [← himg]; exact mem_image_of_mem f p.2⟩
  change IsProperMap g at hproper
  rintro y ⟨⟨p, ⟨hpM, hpU⟩, rfl⟩, hy⟩
  by_contra hne
  let E : Set U := {q | q.1 ∉ interior M}
  have hEc : IsClosed E :=
    (isOpen_interior.preimage continuous_subtype_val).isClosed_compl
  have hEclosed : IsClosed (g '' E) := hproper.isClosedMap E hEc
  have hpE : g ⟨p, hpU⟩ ∉ g '' E := by
    rintro ⟨q, hqE, hq⟩
    have hqf : q.1 ∉ frontier M :=
      fun hf => hne ⟨q.1, ⟨hf, q.2⟩, congrArg Subtype.val hq⟩
    have hqM : q.1 ∈ M := hsat p hpU q.1 q.2 (congrArg Subtype.val hq) hpM
    exact hqE (by
      rw [hM.frontier_eq] at hqf
      by_contra hqI
      exact hqf ⟨hqM, hqI⟩)
  let G : Set B := (g '' E)ᶜ
  have hGopen : IsOpen G := hEclosed.isOpen_compl
  have hpG : g ⟨p, hpU⟩ ∈ G := hpE
  have hGsub : G ⊆ (Subtype.val ⁻¹' (f '' (M ∩ U)) : Set B) := by
    intro z hz
    have hzB : z.1 ∈ f '' U := by
      rw [himg]
      exact z.2
    obtain ⟨z', hz'U, hz'z⟩ := hzB
    have hzI : z' ∈ interior M := by
      by_contra hzI
      exact hz ⟨⟨z', hz'U⟩, hzI, Subtype.ext hz'z⟩
    exact ⟨z', ⟨interior_subset hzI, hz'U⟩, hz'z⟩
  have hrel : g ⟨p, hpU⟩ ∈ interior
      (Subtype.val ⁻¹' (f '' (M ∩ U)) : Set B) :=
    mem_interior.mpr ⟨G, hGsub, hGopen, hpG⟩
  exact hy ⟨g ⟨p, hpU⟩, hrel, rfl⟩

end DifferentialGeometry.Topology
