import DifferentialGeometry.Geometry.Exponential.Flat.CrystallographicTrace
import DifferentialGeometry.Geometry.Exponential.Flat.OrthogonalTraceEnds
import DifferentialGeometry.Geometry.Affine.Crystallographic.CrystallographicRestriction

set_option autoImplicit false

noncomputable section

open Module

namespace DifferentialGeometry.Geometry.FlatSurface

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem affineFree_linear_order_cases (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3))
    [instH : Finite (affineLinearHom.comp G.subtype).range] (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (γ : G) (hpos : 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap) :
    orderOf γ.val.linearIsometryEquiv = 1 ∨ orderOf γ.val.linearIsometryEquiv = 2 ∨
    orderOf γ.val.linearIsometryEquiv = 3 ∨ orderOf γ.val.linearIsometryEquiv = 4 ∨
    orderOf γ.val.linearIsometryEquiv = 6 := by
  have _ := instH
  have _ := hfree
  exact DifferentialGeometry.Geometry.EuclideanAffine.orderOf_cases_of_lattice
    γ.val.linearIsometryEquiv b (affineTranslationModule_map_linearIsometryEquiv_eq G b hb γ) hpos

theorem affineFree_linear_power_cases (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3))
    [instH : Finite (affineLinearHom.comp G.subtype).range] (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (γ : G) (hpos : 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap) :
    γ.val.linearIsometryEquiv = 1 ∨ γ.val.linearIsometryEquiv ^ 2 = 1 ∨
    γ.val.linearIsometryEquiv ^ 3 = 1 ∨ γ.val.linearIsometryEquiv ^ 4 = 1 ∨
    γ.val.linearIsometryEquiv ^ 6 = 1 := by
  rcases affineFree_linear_order_cases G b hb hfree γ hpos with h | h | h | h | h
  · left
    exact orderOf_eq_one_iff.mp h
  · right; left
    simpa only [h] using pow_orderOf_eq_one γ.val.linearIsometryEquiv
  · right; right; left
    simpa only [h] using pow_orderOf_eq_one γ.val.linearIsometryEquiv
  · right; right; right; left
    simpa only [h] using pow_orderOf_eq_one γ.val.linearIsometryEquiv
  · right; right; right; right
    simpa only [h] using pow_orderOf_eq_one γ.val.linearIsometryEquiv

end DifferentialGeometry.Geometry.FlatSurface
