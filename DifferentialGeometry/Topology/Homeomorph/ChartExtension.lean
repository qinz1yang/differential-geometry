import Mathlib.Topology.OpenPartialHomeomorph.Composition
import DifferentialGeometry.Topology.Homeomorph.SupportedLocalEmbedding
import Mathlib.Topology.Order
import DifferentialGeometry.Topology.Homeomorph.ConjugateFamily

open Set

namespace OpenPartialHomeomorph

theorem exists_homeomorph_extension {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (e : OpenPartialHomeomorph X Y) (F : Y ≃ₜ Y)
    {K : Set Y} (hK : IsCompact K) (hKt : K ⊆ e.target) (hfix : EqOn F id Kᶜ) :
    ∃ H : X ≃ₜ X,
      (∀ x ∈ e.source, H x = e.symm (F (e x))) ∧
      (∀ x ∈ e.source, H.symm x = e.symm (F.symm (e x))) ∧
      IsCompact (e.symm '' K) ∧ e.symm '' K ⊆ e.source ∧
      EqOn H id (e.symm '' K)ᶜ ∧ EqOn H.symm id (e.symm '' K)ᶜ ∧
      ∀ A : Set X, H '' A = (A \ e.source) ∪
        e.symm '' (F '' (e '' (A ∩ e.source))) := by
  have hfixi : EqOn F.symm id Kᶜ := by
    intro p hp
    apply F.injective
    exact (F.apply_symm_apply p).trans (hfix hp).symm
  have hD : Continuous (fun q : PUnit.{1} × Y => F q.2) :=
    F.continuous.comp continuous_snd
  have hDi : Continuous (fun q : PUnit.{1} × Y => F.symm q.2) :=
    F.symm.continuous.comp continuous_snd
  obtain ⟨J, -, -, hJ, hJfix⟩ :=
    e.exists_conjugate_homeomorph_family (P := PUnit.{1}) (D := fun _ => F)
      hD hDi hK hKt (fun _ => ⟨hfix, hfixi⟩)
  let H : X ≃ₜ X := J PUnit.unit
  have hH (x : X) (hx : x ∈ e.source) : H x = e.symm (F (e x)) := by
    change J PUnit.unit x = e.symm (F (e x))
    rw [(hJ PUnit.unit x).1, e.conjugateMap_of_mem F hx]
  have hHsymm (x : X) (hx : x ∈ e.source) : H.symm x = e.symm (F.symm (e x)) := by
    change (J PUnit.unit).symm x = e.symm (F.symm (e x))
    rw [(hJ PUnit.unit x).2, e.conjugateMap_of_mem F.symm hx]
  have hHfix : EqOn H id (e.symm '' K)ᶜ := (hJfix PUnit.unit).1
  have hHfixsymm : EqOn H.symm id (e.symm '' K)ᶜ := (hJfix PUnit.unit).2
  have hKs : e.symm '' K ⊆ e.source := by
    rintro x ⟨p, hp, rfl⟩
    exact e.map_target (hKt hp)
  refine ⟨H, hH, hHsymm, hK.image_of_continuousOn (e.continuousOn_symm.mono hKt),
    hKs, hHfix, hHfixsymm, ?_⟩
  intro A
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hxs : x ∈ e.source
    · exact Or.inr ⟨F (e x), ⟨e x, ⟨x, ⟨hx, hxs⟩, rfl⟩, rfl⟩, (hH x hxs).symm⟩
    · have hxe : x ∉ e.symm '' K := fun h => hxs (hKs h)
      rw [hHfix hxe]
      exact Or.inl ⟨hx, hxs⟩
  · rintro (hy | ⟨p, ⟨q, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨y, hy.1, hHfix (fun h => hy.2 (hKs h))⟩
    · exact ⟨x, hx.1, hH x hx.2⟩

theorem eqOn_comp_of_chart_extensions
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (c : OpenPartialHomeomorph X Y) (e : OpenPartialHomeomorph X Z)
    (F : Z → Z) {K : Set Z} (hK : K ⊆ (c.symm.trans e).target)
    (R₀ : X → X) (R₁ : Y → Y)
    (hR₀ : ∀ x ∈ e.source, R₀ x = e.symm (F (e x)))
    (hR₁ : ∀ y ∈ (c.symm.trans e).source,
      R₁ y = (c.symm.trans e).symm (F ((c.symm.trans e) y)))
    (hfix₀ : EqOn R₀ id (e.symm '' K)ᶜ)
    (hfix₁ : EqOn R₁ id ((c.symm.trans e).symm '' K)ᶜ) :
    EqOn (R₁ ∘ c) (c ∘ R₀) c.source := by
  let f := c.symm.trans e
  intro x hx
  change R₁ (c x) = c (R₀ x)
  by_cases hxe : x ∈ e.source
  · have hcf : c x ∈ f.source := by
      refine ⟨c.map_source hx, ?_⟩
      change c.symm (c x) ∈ e.source
      rwa [c.left_inv hx]
    have hfx : f (c x) = e x := by
      change e (c.symm (c x)) = e x
      rw [c.left_inv hx]
    rw [hR₁ _ hcf, hfx, hR₀ _ hxe]
    rfl
  · have hxc : x ∉ e.symm '' K := by
      rintro ⟨p, hp, hpx⟩
      exact hxe (hpx ▸ e.map_target (hK hp).1)
    have hcxf : c x ∉ f.symm '' K := by
      rintro ⟨p, hp, hpc⟩
      have hec : e.symm p ∈ c.source := (hK hp).2
      have he : e.symm p = x := c.injOn hec hx hpc
      exact hxc ⟨p, hp, he⟩
    rw [hfix₀ hxc, hfix₁ hcxf]
    rfl

end OpenPartialHomeomorph
