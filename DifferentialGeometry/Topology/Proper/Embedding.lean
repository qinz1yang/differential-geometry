module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Sequences

@[expose] public section

set_option autoImplicit false

open Set Function Filter Topology

namespace DifferentialGeometry.Topology

theorem isEmbedding_of_proper_factor {M Y' Y : Type*} [TopologicalSpace M]
    [TopologicalSpace Y'] [TopologicalSpace Y] [T2Space Y] [FrechetUrysohnSpace Y] {X : Set M} {f₀ : M → Y'} {Θ : Y' → Y}
    (hf₀ : ContinuousOn f₀ X) (hΘ : ContinuousOn Θ (f₀ '' X))
    (hprop : ∀ K ⊆ Θ '' (f₀ '' X), IsCompact K →
      IsCompact (X ∩ (fun p => Θ (f₀ p)) ⁻¹' K))
    (hinj : ∀ p ∈ X, ∀ p' ∈ X, Θ (f₀ p) = Θ (f₀ p') → f₀ p = f₀ p') :
    Topology.IsEmbedding (fun x : f₀ '' X => Θ x) := by
  set D := f₀ '' X with hD
  set B := Θ '' D with hB
  let f₀X : X → D := fun p => ⟨f₀ p, mem_image_of_mem f₀ p.2⟩
  let g' : D → B := fun x => ⟨Θ x, mem_image_of_mem Θ x.2⟩
  let fX : X → B := fun p => g' (f₀X p)
  have hf₀X : Continuous f₀X := hf₀.domRestrict.subtype_mk _
  have hg' : Continuous g' := hΘ.domRestrict.subtype_mk _
  have hfX : Continuous fX := hg'.comp hf₀X
  have hsurj : Surjective fX := by
    rintro ⟨b, x, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  have : CompactlyCoherentSpace B := inferInstance
  have hproper : IsProperMap fX := by
    refine _root_.isProperMap_iff_isCompact_preimage.mpr ⟨hfX, fun K hK => ?_⟩
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' (fX ⁻¹' K) = X ∩ (fun p => Θ (f₀ p)) ⁻¹' (Subtype.val '' K) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.2, fX q, hq, rfl⟩
      · rintro ⟨hpX, b, hbK, hb⟩
        refine ⟨⟨p, hpX⟩, ?_, rfl⟩
        have : fX ⟨p, hpX⟩ = b := Subtype.ext hb.symm
        change fX ⟨p, hpX⟩ ∈ K
        rw [this]
        exact hbK
    rw [himg]
    refine hprop _ ?_ (hK.image continuous_subtype_val)
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  have hq : Topology.IsQuotientMap fX := hproper.isClosedMap.isQuotientMap hfX hsurj
  let φ : B → D := fun b => f₀X (surjInv hsurj b)
  have hφfX : φ ∘ fX = f₀X := by
    funext p
    set p'' : X := surjInv hsurj (fX p) with hp''
    have h1 : fX p'' = fX p := surjInv_eq hsurj (fX p)
    have h2 : Θ (f₀ (p'' : M)) = Θ (f₀ (p : M)) := congrArg Subtype.val h1
    exact Subtype.ext (hinj _ p''.2 _ p.2 h2)
  have hφ : Continuous φ := hq.continuous_iff.mpr (by rw [hφfX]; exact hf₀X)
  have hleft : LeftInverse φ g' := by
    rintro ⟨x, p, hp, rfl⟩
    exact congrFun hφfX ⟨p, hp⟩
  exact Topology.IsEmbedding.subtypeVal.comp (hleft.isEmbedding hφ hg')

end DifferentialGeometry.Topology
