module

public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem sdiff_relInt_eq_of_eq_sdiff
    {T : Type*} [TopologicalSpace T] {A X K : Set T} (hcov : A \ K ⊆ X)
    (hrel : Subtype.val '' interior ((Subtype.val : A → T) ⁻¹' X) = X \ K) :
    A \ (Subtype.val '' interior ((Subtype.val : A → T) ⁻¹' X)) = K ∩ A := by
  rw [hrel]
  ext z
  constructor
  · rintro ⟨hzA, hz⟩
    by_cases hzK : z ∈ K
    · exact ⟨hzK, hzA⟩
    · exact absurd ⟨hcov ⟨hzA, hzK⟩, hzK⟩ hz
  · rintro ⟨hzK, hzA⟩
    exact ⟨hzA, fun h => h.2 hzK⟩

theorem relInt_eq_sdiff_of_isClosed
    {T : Type*} [TopologicalSpace T] {A X K : Set T} (hK : IsClosed K)
    (hXA : X ⊆ A) (hcov : A \ K ⊆ X)
    (hlim : ∀ p ∈ X ∩ K, p ∈ closure (A \ X)) :
    (Subtype.val '' interior ((Subtype.val : A → T) ⁻¹' X)) = X \ K ∧
      A \ (Subtype.val '' interior ((Subtype.val : A → T) ⁻¹' X)) = K ∩ A := by
  have hmain : Subtype.val '' interior ((Subtype.val : A → T) ⁻¹' X) = X \ K := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      have hpX : p.1 ∈ X := interior_subset (s := (Subtype.val : A → T) ⁻¹' X) hp
      refine ⟨hpX, fun hpK => ?_⟩
      obtain ⟨U, hU, hUX⟩ := (mem_nhds_subtype _ _ _).1 (mem_interior_iff_mem_nhds.1 hp)
      obtain ⟨z, hzU, hzA, hzX⟩ := mem_closure_iff_nhds.1 (hlim p.1 ⟨hpX, hpK⟩) U hU
      exact hzX (hUX (show (⟨z, hzA⟩ : A) ∈ (Subtype.val : A → T) ⁻¹' U from hzU))
    · rintro p ⟨hpX, hpK⟩
      refine ⟨⟨p, hXA hpX⟩, ?_, rfl⟩
      rw [mem_interior_iff_mem_nhds]
      refine (mem_nhds_subtype _ _ _).2 ⟨Kᶜ, hK.isOpen_compl.mem_nhds hpK, ?_⟩
      rintro ⟨z, hzA⟩ (hz : z ∉ K)
      exact hcov ⟨hzA, hz⟩
  exact ⟨hmain, sdiff_relInt_eq_of_eq_sdiff hcov hmain⟩

end DifferentialGeometry.Topology
