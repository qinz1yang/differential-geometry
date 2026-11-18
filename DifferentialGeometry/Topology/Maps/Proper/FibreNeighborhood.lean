module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sequences

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_isOpen_fibre_subset_of_isClosedMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsClosedMap f) {N : Set X} (hN : IsOpen N)
    {y₀ : Y} (hfib : f ⁻¹' {y₀} ⊆ N) :
    ∃ U : Set Y, IsOpen U ∧ y₀ ∈ U ∧ f ⁻¹' U ⊆ N := by
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ f ⁻¹' {y}, x ∈ N :=
    hf.eventually_nhds_fiber y₀ fun x hx => hN.mem_nhds (hfib hx)
  rw [eventually_nhds_iff] at hev
  obtain ⟨U, hUN, hUo, hyU⟩ := hev
  exact ⟨U, hUo, hyU, fun x hx => hUN (f x) hx x rfl⟩

theorem exists_isOpen_fibre_subset_of_properOn {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {f : X → Y} {U : Set X}
    {Bs : Set Y} (hcont : ContinuousOn f U) (himg : f '' U = Bs)
    (hproper : ∀ Kc ⊆ Bs, IsCompact Kc → IsCompact (U ∩ f ⁻¹' Kc)) {N : Set X} (hN : IsOpen N)
    {y₀ : Y} (hy₀ : y₀ ∈ Bs) (hfib : U ∩ f ⁻¹' {y₀} ⊆ N) :
    ∃ O : Set Y, IsOpen O ∧ y₀ ∈ O ∧ ∀ q ∈ U, f q ∈ O → q ∈ N := by
  have hmaps : ∀ q ∈ U, f q ∈ Bs := fun q hq => himg ▸ mem_image_of_mem f hq
  let g : U → Bs := fun q => ⟨f q, hmaps q.1 q.2⟩
  have hgc : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
  have hgp : IsProperMap g := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hgc, fun K hK => ?_⟩
    have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hc := hproper _ (Subtype.coe_image_subset _ _) hK'
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hc using 1
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      exact ⟨q'.2, g q', hq', rfl⟩
    · rintro ⟨hqU, z, hzK, hz⟩
      refine ⟨⟨q, hqU⟩, ?_, rfl⟩
      have : g ⟨q, hqU⟩ = z := Subtype.ext hz.symm
      change g ⟨q, hqU⟩ ∈ K
      rw [this]
      exact hzK
  have hN' : IsOpen {q : U | (q : X) ∈ N} := hN.preimage continuous_subtype_val
  have hfib' : g ⁻¹' {⟨y₀, hy₀⟩} ⊆ {q : U | (q : X) ∈ N} := by
    rintro ⟨q, hqU⟩ hq
    exact hfib ⟨hqU, congrArg Subtype.val hq⟩
  obtain ⟨Osub, hOsub, hyOsub, hOsubN⟩ :=
    DifferentialGeometry.Topology.exists_isOpen_fibre_subset_of_isClosedMap
      hgp.isClosedMap hN' hfib'
  obtain ⟨O, hO, hOpre⟩ := isOpen_induced_iff.mp hOsub
  refine ⟨O, hO, ?_, ?_⟩
  · change (⟨y₀, hy₀⟩ : Bs) ∈ Subtype.val ⁻¹' O
    rw [hOpre]
    exact hyOsub
  · intro q hqU hqO
    have hqOsub : (⟨f q, hmaps q hqU⟩ : Bs) ∈ Osub := by
      rw [← hOpre]
      exact hqO
    have hgq : g ⟨q, hqU⟩ = ⟨f q, hmaps q hqU⟩ := Subtype.ext rfl
    exact hOsubN (by
      change g ⟨q, hqU⟩ ∈ Osub
      rw [hgq]
      exact hqOsub)

end DifferentialGeometry.Topology
