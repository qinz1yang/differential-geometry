module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

section

noncomputable section
open Set Filter Topology
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem IsLocalHomeomorphOn.exists_openPartialHomeomorph_of_injOn [Nonempty X]
    {f : X → Y} {Ω : Set X} (hf : IsLocalHomeomorphOn f Ω)
    (hΩ : IsOpen Ω) (hi : InjOn f Ω) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = Ω ∧ e.target = f '' Ω ∧ (e : X → Y) = f := by
  let e := hi.toPartialEquiv f Ω
  have hcont : ContinuousOn e e.source := by
    simpa [e] using hf.continuousOn
  have hopen : IsOpenMap (e.source.domRestrict e) := by
    change IsOpenMap (Ω.domRestrict f)
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    have he : Filter.map (Ω.domRestrict f) (𝓝 x) = 𝓝 (f x) := by
      change Filter.map (f ∘ Subtype.val) (𝓝 x) = _
      rw [← Filter.map_map, hΩ.isOpenEmbedding_subtypeVal.map_nhds_eq, hf.map_nhds_eq x.property]
    exact he.ge
  let E := OpenPartialHomeomorph.ofContinuousOpenRestrict e hcont hopen hΩ
  exact ⟨E, rfl, rfl, rfl⟩

theorem IsLocalHomeomorphOn.isOpenEmbedding_restrict_of_injOn
    {f : X → Y} {Ω : Set X} (hf : IsLocalHomeomorphOn f Ω)
    (hΩ : IsOpen Ω) (hi : InjOn f Ω) : IsOpenEmbedding (Ω.domRestrict f) := by
  by_cases hne : Ω.Nonempty
  · obtain ⟨x, hx⟩ := hne
    let : Nonempty X := ⟨x⟩
    obtain ⟨e, hsource, -, hcoe⟩ :=
      IsLocalHomeomorphOn.exists_openPartialHomeomorph_of_injOn hf hΩ hi
    rw [← hsource, ← hcoe]
    exact e.isOpenEmbedding_restrict
  · have hempty : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst Ω
    exact IsOpenEmbedding.of_isEmpty _

end

end
