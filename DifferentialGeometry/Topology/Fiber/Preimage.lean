module

public import Mathlib.Topology.Defs.Induced

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem preimage_subtype_eq_image_preimage_of_isEmbedding {X W B B' : Type*}
    [TopologicalSpace B] [TopologicalSpace B']
    {psi : X ≃ W} {P : Set W} {proj : P → B'} {q : X → B} {iota : B' → B}
    (hiota : Topology.IsEmbedding iota) (hproj : ∀ x : P, iota (proj x) = q (psi.symm x))
    (hpre : ∀ x, q x ∈ range iota → psi x ∈ P) (S : Set B') :
    {x | ∃ h : x ∈ P, proj ⟨x, h⟩ ∈ S} = psi '' (q ⁻¹' (iota '' S)) := by
  ext x
  constructor
  · rintro ⟨hxP, hxS⟩
    refine ⟨psi.symm x, ?_, psi.apply_symm_apply x⟩
    exact ⟨proj ⟨x, hxP⟩, hxS, hproj ⟨x, hxP⟩⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_preimage] at hu
    rcases hu with ⟨y, hyS, hiy⟩
    have hP : psi u ∈ P := hpre u ⟨y, hiy⟩
    refine ⟨hP, ?_⟩
    have h1 : iota (proj ⟨psi u, hP⟩) = iota y := by
      rw [hproj, Equiv.symm_apply_apply, hiy]
    rw [hiota.injective h1]
    exact hyS

theorem preimage_subtype_eq_image_inter_preimage_of_isEmbedding {X W B B' : Type*}
    [TopologicalSpace B] [TopologicalSpace B']
    {psi : X ≃ W} {P : Set W} {U : Set X} {proj : P → B'} {q : X → B} {iota : B' → B}
    (hiota : Topology.IsEmbedding iota) (hP : P = psi '' U)
    (hproj : ∀ x : P, iota (proj x) = q (psi.symm x)) (S : Set B') :
    {x | ∃ h : x ∈ P, proj ⟨x, h⟩ ∈ S} = psi '' (U ∩ q ⁻¹' (iota '' S)) := by
  ext x
  constructor
  · rintro ⟨hxP, hxS⟩
    have hxU : x ∈ psi '' U := hP ▸ hxP
    obtain ⟨u, hu, rfl⟩ := hxU
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    rw [mem_preimage]
    have h := hproj ⟨psi u, hxP⟩
    rw [Equiv.symm_apply_apply] at h
    rw [← h]
    exact mem_image_of_mem iota hxS
  · rintro ⟨u, ⟨hu, hq⟩, rfl⟩
    have hPmem : psi u ∈ P := by
      rw [hP]
      exact ⟨u, hu, rfl⟩
    rw [mem_preimage] at hq
    rcases hq with ⟨y, hyS, hiy⟩
    refine ⟨hPmem, ?_⟩
    have h1 : iota (proj ⟨psi u, hPmem⟩) = iota y := by
      rw [hproj, Equiv.symm_apply_apply, hiy]
    rw [hiota.injective h1]
    exact hyS

end DifferentialGeometry.Topology
