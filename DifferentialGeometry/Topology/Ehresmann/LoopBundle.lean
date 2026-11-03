module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.Ehresmann.FibreProjectionOpen
public import DifferentialGeometry.Topology.Connected.OpenMap

@[expose] public section

set_option autoImplicit false

open Set Function Topology

noncomputable section

namespace DifferentialGeometry.Topology

section Connected

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

end Connected

section Loop

variable {E Q Wt H : Type*} [TopologicalSpace E] [TopologicalSpace Q] [TopologicalSpace Wt]
  [TopologicalSpace H] [T2Space H] {X : Set Wt} {f : Wt → H} {Bs : Set H} {l : Circle → H}

theorem exists_circleBase_of_loop (hlc : Continuous l) (hli : Injective l)
    (hlB : range l ⊆ Bs) (hfc : ContinuousOn f X)
    (hchart : ∀ y ∈ range l, ∃ (σ : E → H) (φ : E × Q → Wt) (O : Set H) (x₀ : E), σ x₀ = y ∧
      IsEmbedding σ ∧ IsOpen O ∧ range σ = Bs ∩ O ∧ Continuous φ ∧
      range φ = X ∩ f ⁻¹' range σ ∧ ∀ x z, f (φ (x, z)) = σ x) :
    ∃ p : (X ∩ f ⁻¹' range l : Set Wt) → Circle, Continuous p ∧ IsOpenMap p ∧
      ∀ x, l (p x) = f x := by
  have hemb : IsEmbedding l := (hlc.isClosedEmbedding hli).isEmbedding
  let g : Circle ≃ₜ range l := hemb.toHomeomorph
  let π : (X ∩ f ⁻¹' range l : Set Wt) → range l := fun q => ⟨f q, q.2.2⟩
  have hπo : IsOpenMap π := isOpenMap_restrict_fibreProj hlB hchart
  have hπc : Continuous π :=
    (hfc.comp_continuous continuous_subtype_val fun q => q.2.1).subtype_mk _
  refine ⟨fun q => g.symm (π q), g.symm.continuous.comp hπc, g.symm.isOpenMap.comp hπo, ?_⟩
  intro q
  have h := congrArg Subtype.val (g.apply_symm_apply (π q))
  exact h

omit [T2Space H] in
theorem isPreconnected_preimage_loop (hlc : Continuous l) (hlB : range l ⊆ Bs)
    (hchart : ∀ y ∈ range l, ∃ (σ : E → H) (φ : E × Q → Wt) (O : Set H) (x₀ : E), σ x₀ = y ∧
      IsEmbedding σ ∧ IsOpen O ∧ range σ = Bs ∩ O ∧ Continuous φ ∧
      range φ = X ∩ f ⁻¹' range σ ∧ ∀ x z, f (φ (x, z)) = σ x)
    (hne : ∀ y ∈ range l, (X ∩ f ⁻¹' {y}).Nonempty)
    (hfib : ∀ y ∈ range l, IsPreconnected (X ∩ f ⁻¹' {y})) :
    IsPreconnected (X ∩ f ⁻¹' range l) := by
  let π : (X ∩ f ⁻¹' range l : Set Wt) → range l := fun q => ⟨f q, q.2.2⟩
  have hπo : IsOpenMap π := isOpenMap_restrict_fibreProj hlB hchart
  have : PreconnectedSpace (range l) := Subtype.preconnectedSpace (isPreconnected_range hlc)
  have hπs : Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨q, hqX, hqy⟩ := hne y hy
    have hqy' : f q = y := hqy
    exact ⟨⟨q, hqX, by rw [mem_preimage, hqy']; exact hy⟩, Subtype.ext hqy'⟩
  have hfib' : ∀ b, IsPreconnected (π ⁻¹' {b}) := by
    rintro ⟨y, hy⟩
    have himg : Subtype.val '' (π ⁻¹' {⟨y, hy⟩}) = X ∩ f ⁻¹' {y} := by
      ext q
      constructor
      · rintro ⟨q', hq', rfl⟩
        have : f q' = y := congrArg Subtype.val hq'
        exact ⟨q'.2.1, this⟩
      · rintro ⟨hqX, hqy⟩
        have hqy' : f q = y := hqy
        exact ⟨⟨q, hqX, by rw [mem_preimage, hqy']; exact hy⟩, Subtype.ext hqy', rfl⟩
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (himg ▸ hfib y hy)
  have hP : PreconnectedSpace (X ∩ f ⁻¹' range l : Set Wt) :=
    preconnectedSpace_of_isOpenMap_fibres hπo hπs hfib'
  have := (isPreconnected_univ (α := (X ∩ f ⁻¹' range l : Set Wt))).image Subtype.val
    continuous_subtype_val.continuousOn
  rwa [image_univ, Subtype.range_coe] at this

end Loop

end DifferentialGeometry.Topology
