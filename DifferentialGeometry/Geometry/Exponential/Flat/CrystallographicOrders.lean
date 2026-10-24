import DifferentialGeometry.Geometry.Exponential.Flat.CrystallographicTrace
import DifferentialGeometry.Geometry.Exponential.Flat.OrthogonalTraceEnds
import DifferentialGeometry.Geometry.Affine.Crystallographic.CrystallographicRestriction

set_option autoImplicit false

noncomputable section

open Module

namespace DifferentialGeometry.Geometry.FlatSurface

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem affineTranslationModule_linear_map_eq
    (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G) (γ : G) :
    Submodule.map (γ.val.linearIsometryEquiv.toLinearMap.restrictScalars ℤ)
      (Submodule.span ℤ (Set.range b)) = Submodule.span ℤ (Set.range b) := by
  rw [hb]
  apply le_antisymm
  · rintro v ⟨u, hu, rfl⟩
    exact affineTranslationModule_linear_mem G γ hu
  · intro v hv
    refine ⟨γ.val.linearIsometryEquiv.symm v, ?_, ?_⟩
    · have hi := affineTranslationModule_linear_mem G γ⁻¹ hv
      have hleft : (((γ⁻¹ : G) : E3 ≃ᵃⁱ[ℝ] E3).linearIsometryEquiv) *
          γ.val.linearIsometryEquiv = 1 := by
        have h := congrArg (fun a : G => (affineLinearHom.comp G.subtype) a)
          (inv_mul_cancel (γ : G))
        simp only [map_mul, map_one] at h
        change (γ⁻¹ : G).val.linearIsometryEquiv * γ.val.linearIsometryEquiv = 1 at h
        exact h
      have he : γ.val.linearIsometryEquiv.symm =
          ((γ⁻¹ : G) : E3 ≃ᵃⁱ[ℝ] E3).linearIsometryEquiv :=
        inv_eq_of_mul_eq_one_left hleft
      rwa [← he] at hi
    · exact γ.val.linearIsometryEquiv.apply_symm_apply v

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
    γ.val.linearIsometryEquiv b (affineTranslationModule_linear_map_eq G b hb γ) hpos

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
