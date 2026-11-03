module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

open Set Topology

namespace DifferentialGeometry.Topology.FiberBundle

theorem isCompact_preimage_of_locallyTrivial {E B F : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace F] [CompactSpace F] [LocallyCompactSpace B]
    [T2Space B] {p : E → B} (_hp : Continuous p)
    (hloc : ∀ b, ∃ U ∈ 𝓝 b, ∃ Φ : p ⁻¹' U ≃ₜ U × F, ∀ x, (Φ x).1 = p x)
    {K : Set B} (hK : IsCompact K) : IsCompact (p ⁻¹' K) := by
  classical
  choose U hU hΦ hproj using hloc
  choose C hC hCb hCU using fun b =>
    exists_compact_subset (isOpen_interior) (mem_interior_iff_mem_nhds.mpr (hU b))
  have hcover : K ⊆ ⋃ b, interior (C b) := by
    intro b hb
    exact mem_iUnion.mpr ⟨b, hCb b⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun b => interior (C b))
    (fun b => isOpen_interior) hcover
  have hlocomp : ∀ b ∈ t, IsCompact (p ⁻¹' (K ∩ C b)) := by
    intro b _
    have hKC : IsCompact (K ∩ C b) := hK.inter_right (hC b).isClosed
    have hpre : IsCompact (Subtype.val ⁻¹' (K ∩ C b) : Set (U b)) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hKC
      · intro x hx
        exact ⟨⟨x, interior_subset (hCU b hx.2)⟩, rfl⟩
    let S : Set (U b × F) :=
      ((Subtype.val ⁻¹' (K ∩ C b) : Set (U b)) ×ˢ (univ : Set F))
    let T : Set (p ⁻¹' U b) := (hΦ b).symm '' S
    have hprod : IsCompact S := hpre.prod isCompact_univ
    have hT : IsCompact T := hprod.image (hΦ b).symm.continuous
    have heq : Subtype.val '' T = p ⁻¹' (K ∩ C b) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hzS, rfl⟩ := hy
        have hp : p (((hΦ b).symm z : p ⁻¹' U b) : E) = z.1 := by
          calc
            p (((hΦ b).symm z : p ⁻¹' U b) : E)
                = ((hΦ b) ((hΦ b).symm z)).1 := (hproj b _).symm
            _ = z.1 := by rw [Homeomorph.apply_symm_apply]
        exact ⟨hp ▸ hzS.1.1, hp ▸ hzS.1.2⟩
      · intro hx
        have hxU : p x ∈ U b := interior_subset (hCU b hx.2)
        let xU : p ⁻¹' U b := ⟨x, hxU⟩
        refine ⟨(hΦ b).symm ((hΦ b) xU), ⟨(hΦ b) xU, ⟨?_, mem_univ _⟩, rfl⟩, ?_⟩
        · change ((hΦ b) xU).1.val ∈ K ∩ C b
          rw [hproj b xU]
          exact ⟨hx.1, hx.2⟩
        · exact congrArg Subtype.val ((hΦ b).symm_apply_apply xU)
    have himage : IsCompact (Subtype.val '' T) := hT.image continuous_subtype_val
    rw [heq] at himage
    exact himage
  have hcov : p ⁻¹' K = ⋃ b ∈ t, p ⁻¹' (K ∩ C b) := by
    ext x
    constructor
    · intro hx
      have hxK : p x ∈ K := hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (ht hxK)
      exact mem_iUnion₂.mpr ⟨b, hb, hxK, interior_subset hxb⟩
    · intro hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      exact hxb.1
  rw [hcov]
  exact t.isCompact_biUnion fun b hb => hlocomp b hb

end DifferentialGeometry.Topology.FiberBundle
