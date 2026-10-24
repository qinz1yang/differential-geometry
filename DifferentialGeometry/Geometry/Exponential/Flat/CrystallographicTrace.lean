import Mathlib.Analysis.InnerProductSpace.Trace
import DifferentialGeometry.Geometry.Exponential.Flat.EuclideanAxis
import DifferentialGeometry.Geometry.Exponential.Flat.LatticeHolonomyMatrices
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

theorem fixedVector_trace_bounds (L : E3 ≃ₗᵢ[ℝ] E3) (q : E3) (hq : q ≠ 0)
    (hfix : L q = q) :
    -1 ≤ LinearMap.trace ℝ E3 L.toLinearMap ∧ LinearMap.trace ℝ E3 L.toLinearMap ≤ 3 :=
  DifferentialGeometry.Geometry.EuclideanAffine.trace_bounds_of_fixed_vector L q hq hfix

theorem affineFree_trace_cases (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3))
    [instH : Finite (affineLinearHom.comp G.subtype).range] (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (γ : G) (hpos : 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap) :
    LinearMap.trace ℝ E3 γ.val.linearIsometryEquiv.toLinearMap = -1 ∨
    LinearMap.trace ℝ E3 γ.val.linearIsometryEquiv.toLinearMap = 0 ∨
    LinearMap.trace ℝ E3 γ.val.linearIsometryEquiv.toLinearMap = 1 ∨
    LinearMap.trace ℝ E3 γ.val.linearIsometryEquiv.toLinearMap = 2 ∨
    LinearMap.trace ℝ E3 γ.val.linearIsometryEquiv.toLinearMap = 3 := by
  have _ := instH
  have _ := hfree
  exact DifferentialGeometry.Geometry.EuclideanAffine.trace_cases_of_lattice
    γ.val.linearIsometryEquiv b (affineTranslationModule_linear_map_eq G b hb γ) hpos

end DifferentialGeometry.Geometry.FlatSurface
