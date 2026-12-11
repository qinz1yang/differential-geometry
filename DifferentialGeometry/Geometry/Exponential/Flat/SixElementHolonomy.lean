module

public import DifferentialGeometry.Geometry.Exponential.Flat.NormalThreeHolonomy
public import DifferentialGeometry.Geometry.Exponential.Flat.NormalThreeNormalizer

public section

set_option autoImplicit false

noncomputable section

open Module

namespace DifferentialGeometry.Geometry.Exponential.Flat

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem affineFree_card_six_holonomy_isCyclic (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3))
    [instH : Finite (affineLinearHom.comp G.subtype).range] (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (hpos : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearMap)
    (hc : Nat.card (affineLinearHom.comp G.subtype).range = 6) :
    IsCyclic (affineLinearHom.comp G.subtype).range := by
  let H := (affineLinearHom.comp G.subtype).range
  obtain ⟨r, hr, hn⟩ := exists_normal_three_of_card_six H hc
  have hr3 : r ^ 3 = 1 := by simpa only [hr] using pow_orderOf_eq_one r
  have hrn : r ≠ 1 := by intro he; rw [he, orderOf_one] at hr; norm_num at hr
  exact affineFree_normal_three_holonomy_isCyclic G b hb hfree hpos r hr3 hrn hn

end DifferentialGeometry.Geometry.Exponential.Flat
