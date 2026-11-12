module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

open Set Filter Topology

namespace DifferentialGeometry.Topology

theorem isConstant_of_isPreconnected_of_locallyInjOn {α Y Z : Type*} [TopologicalSpace α]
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

end DifferentialGeometry.Topology
