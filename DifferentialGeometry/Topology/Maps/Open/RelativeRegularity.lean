module

public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemoval

public section

set_option autoImplicit false
open Set

namespace DifferentialGeometry.Topology

theorem image_subset_closure_relInterior {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {f : X → H} {U : Set X} {B : Set H} (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hopen : ∀ V ⊆ U, IsOpen V → ∃ O : Set H, IsOpen O ∧ O ∩ B = f '' V) {M : Set X}
    (hM : M ⊆ closure (interior M)) :
    f '' (M ∩ U) ⊆ closure (Subtype.val '' interior (Subtype.val ⁻¹' (f '' (M ∩ U)) : Set B)) := by
  rintro _ ⟨p, ⟨hpM, hpU⟩, rfl⟩
  rw [mem_closure_iff]
  intro O hO hyO
  have hV : IsOpen (U ∩ f ⁻¹' O) := hcont.isOpen_inter_preimage hU hO
  obtain ⟨q, hqV, hqM⟩ := mem_closure_iff.mp (hM hpM) _ hV ⟨hpU, hyO⟩
  have hW : IsOpen (U ∩ f ⁻¹' O ∩ interior M) := hV.inter isOpen_interior
  obtain ⟨O', hO', hOW⟩ := hopen _ (fun x hx => by exact hx.1.1) hW
  have hqW : q ∈ U ∩ f ⁻¹' O ∩ interior M := ⟨hqV, hqM⟩
  have hfq : f q ∈ O' ∩ B := hOW ▸ mem_image_of_mem f hqW
  refine ⟨f q, hqV.2, ?_⟩
  refine ⟨⟨f q, hfq.2⟩, ?_, rfl⟩
  rw [mem_interior]
  refine ⟨Subtype.val ⁻¹' O', ?_, hO'.preimage continuous_subtype_val, hfq.1⟩
  intro b hb
  have hbW : (b : H) ∈ f '' (U ∩ f ⁻¹' O ∩ interior M) := by
    rw [← hOW]
    exact ⟨hb, b.2⟩
  obtain ⟨z, hzW, hzb⟩ := hbW
  exact ⟨z, ⟨interior_subset hzW.2, hzW.1.1⟩, hzb⟩

theorem preimage_subset_closure_interior_of_subset_closure_relInterior {X H : Type*}
    [TopologicalSpace X] [TopologicalSpace H] {f : X → H} {U : Set X} {B : Set H}
    (hU : IsOpen U) (hcont : ContinuousOn f U) (hmaps : MapsTo f U B)
    (hopen : ∀ V ⊆ U, IsOpen V → ∃ O : Set H, IsOpen O ∧ O ∩ B = f '' V) {A : Set H}
    (hA : A ⊆ closure (Subtype.val '' interior (Subtype.val ⁻¹' A : Set B))) :
    U ∩ f ⁻¹' A ⊆ closure (interior (U ∩ f ⁻¹' A)) := by
  rintro x ⟨hxU, hxA⟩
  rw [mem_closure_iff]
  intro V hV hxV
  obtain ⟨O, hO, hOB⟩ := hopen (V ∩ U) inter_subset_right (hV.inter hU)
  have hfxO : f x ∈ O ∩ B := hOB ▸ mem_image_of_mem f ⟨hxV, hxU⟩
  obtain ⟨y, hyO, hyA⟩ := mem_closure_iff.mp (hA hxA) O hO hfxO.1
  obtain ⟨hyB, O', hO', hyO', hO'A⟩ := mem_image_interior_preimage_val_iff.mp hyA
  obtain ⟨v, ⟨hvV, hvU⟩, rfl⟩ : y ∈ f '' (V ∩ U) := by
    rw [← hOB]
    exact ⟨hyO, hyB⟩
  refine ⟨v, hvV, ?_⟩
  rw [mem_interior]
  refine ⟨U ∩ f ⁻¹' O', ?_, hcont.isOpen_inter_preimage hU hO', hvU, hyO'⟩
  intro z hz
  exact ⟨hz.1, hO'A ⟨hz.2, hmaps hz.1⟩⟩

end DifferentialGeometry.Topology
