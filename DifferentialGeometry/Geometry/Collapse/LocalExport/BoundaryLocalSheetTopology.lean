module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import DifferentialGeometry.Topology.Proper.Embedding

@[expose] public section

set_option autoImplicit false

open Set Function Filter Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem eqOn_of_isPreconnected_of_locInjOn {α Y Z : Type*} [TopologicalSpace α]
    [TopologicalSpace Y] {L : Set α} (hL : IsPreconnected L) {h : α → Y} (hh : ContinuousOn h L)
    {Zs : Set Y} (hZ : ∀ x ∈ L, h x ∈ Zs) (κ : Y → Z) {c : Z} (hκ : ∀ x ∈ L, κ (h x) = c)
    (hloc : ∀ x ∈ L, ∃ V : Set Y, IsOpen V ∧ h x ∈ V ∧ InjOn κ (Zs ∩ V)) :
    ∀ x ∈ L, ∀ x' ∈ L, h x = h x' := by
  have : PreconnectedSpace L := Subtype.preconnectedSpace hL
  let f : L → Y := fun x => h x
  have hf : Continuous f := hh.domRestrict
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨V, hV, hxV, hinj⟩ := hloc x x.2
    have hpre : f ⁻¹' V ∈ 𝓝 x := hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)
    filter_upwards [hpre] with x' hx'
    exact hinj ⟨hZ x' x'.2, hx'⟩ ⟨hZ x x.2, hxV⟩ ((hκ x' x'.2).trans (hκ x x.2).symm)
  intro x hx x' hx'
  exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x', hx'⟩

theorem isEmbedding_of_proper_factor {M Y' Y : Type*} [TopologicalSpace M]
    [TopologicalSpace Y'] [MetricSpace Y] {X : Set M} {f₀ : M → Y'} {Θ : Y' → Y}
    (hf₀ : ContinuousOn f₀ X) (hΘ : ContinuousOn Θ (f₀ '' X))
    (hprop : ∀ K ⊆ Θ '' (f₀ '' X), IsCompact K →
      IsCompact (X ∩ (fun p => Θ (f₀ p)) ⁻¹' K))
    (hinj : ∀ p ∈ X, ∀ p' ∈ X, Θ (f₀ p) = Θ (f₀ p') → f₀ p = f₀ p') :
    Topology.IsEmbedding (fun x : f₀ '' X => Θ x) := by
  exact DifferentialGeometry.Topology.isEmbedding_of_proper_factor hf₀ hΘ hprop hinj

end DifferentialGeometry.Geometry.Collapse
