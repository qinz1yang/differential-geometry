module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Basic

@[expose] public section

noncomputable section

open Set Function

namespace DifferentialGeometry.Topology

theorem eq_empty_inter_preimage_of_isCompact_relativelyOpen {X H : Type*} [TopologicalSpace X]
    [T2Space X] [ConnectedSpace X] [TopologicalSpace H] (f : X → H) (U : Set X) (Bs : Set H)
    (hU : IsOpen U) (hUne : U ≠ univ) (hcont : ContinuousOn f U) (hmaps : MapsTo f U Bs)
    (hproper : ∀ Kc ⊆ Bs, IsCompact Kc → IsCompact (U ∩ f ⁻¹' Kc)) {Γ : Set H} (hΓB : Γ ⊆ Bs)
    (hΓc : IsCompact Γ) (hΓo : ∃ O : Set H, IsOpen O ∧ O ∩ Bs = Γ) :
    U ∩ f ⁻¹' Γ = ∅ := by
  by_contra hne
  obtain ⟨O, hO, hOΓ⟩ := hΓo
  have heq : U ∩ f ⁻¹' Γ = U ∩ f ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨hxU, hxΓ⟩
      exact ⟨hxU, (hOΓ.symm ▸ hxΓ : f x ∈ O ∩ Bs).1⟩
    · rintro ⟨hxU, hxO⟩
      exact ⟨hxU, hOΓ ▸ ⟨hxO, hmaps hxU⟩⟩
  have hclopen : IsClopen (U ∩ f ⁻¹' Γ) :=
    ⟨(hproper Γ hΓB hΓc).isClosed, heq ▸ hcont.isOpen_inter_preimage hU hO⟩
  rcases isClopen_iff.mp hclopen with h | h
  · exact hne h
  · exact hUne (eq_univ_of_univ_subset (h ▸ inter_subset_left))

end DifferentialGeometry.Topology
