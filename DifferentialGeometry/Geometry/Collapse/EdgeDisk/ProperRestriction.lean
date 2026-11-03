module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

theorem isProperMap_restrictPreimage_inter_isClosed {M H : Type*} [TopologicalSpace M]
    [CompactSpace M] [TopologicalSpace H] [T2Space H] {f : M → H} (hf : Continuous f) (B : Set H)
    {V : Set M} (hV : IsClosed V) :
    IsProperMap (fun x : ↥(f ⁻¹' B ∩ V) => (⟨f x, x.2.1⟩ : B)) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨?_, ?_, ?_⟩
  · exact (hf.comp continuous_subtype_val).subtype_mk _
  · intro C hC
    obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.mp hC
    have himage : (fun x : ↥(f ⁻¹' B ∩ V) => (⟨f x, x.2.1⟩ : B)) '' (Subtype.val ⁻¹' K) =
        Subtype.val ⁻¹' (f '' (K ∩ V)) := by
      ext b
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, ⟨hx, x.2.2⟩, rfl⟩
      · rintro ⟨y, ⟨hyK, hyV⟩, hyb⟩
        refine ⟨⟨y, ?_, hyV⟩, hyK, Subtype.ext hyb⟩
        change f y ∈ B
        rw [hyb]
        exact b.2
    rw [himage]
    exact ((hK.inter hV).isCompact.image hf).isClosed.preimage continuous_subtype_val
  · intro b
    rw [Subtype.isCompact_iff]
    have heq : Subtype.val '' ((fun x : ↥(f ⁻¹' B ∩ V) => (⟨f x, x.2.1⟩ : B)) ⁻¹' {b}) =
        f ⁻¹' {b.1} ∩ V := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨congrArg Subtype.val hz, z.2.2⟩
      · rintro ⟨hx, hxV⟩
        have hxB : f x ∈ B := by
          rw [mem_preimage, mem_singleton_iff] at hx
          rw [hx]
          exact b.2
        exact ⟨⟨x, hxB, hxV⟩, Subtype.ext hx, rfl⟩
    rw [heq]
    exact ((isClosed_singleton.preimage hf).inter hV).isCompact

theorem isCompact_preimage_inter_of_isCompact {M H : Type*} [TopologicalSpace M]
    [CompactSpace M] [TopologicalSpace H] [T2Space H] {f : M → H} (hf : Continuous f)
    {V : Set M} (hV : IsClosed V) {K : Set H} (hK : IsCompact K) :
    IsCompact (f ⁻¹' K ∩ V) :=
  ((hK.isClosed.preimage hf).inter hV).isCompact

theorem isCompact_preimage_of_subset_compact_prod {Y Z T : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T] [CompactSpace T] {Φ : Y × T → Z}
    (hΦ : Continuous Φ) {C : Set Z} (hC : IsClosed C) {Q : Set Y} (hQ : IsCompact Q)
    (hsub : Φ ⁻¹' C ⊆ Q ×ˢ univ) : IsCompact (Φ ⁻¹' C) :=
  (hQ.prod isCompact_univ).of_isClosed_subset (hC.preimage hΦ) hsub

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
