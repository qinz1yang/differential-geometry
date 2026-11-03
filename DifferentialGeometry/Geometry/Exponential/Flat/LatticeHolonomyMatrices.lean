module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.OrderOfElement
public import DifferentialGeometry.Geometry.Exponential.Flat.AffineTranslations
public import DifferentialGeometry.Geometry.Affine.Crystallographic.LatticeMatrices

@[expose] public section

set_option autoImplicit false

noncomputable section

open Module

namespace DifferentialGeometry.Geometry.FlatSurface

variable {V : Type*} [instV : NormedAddCommGroup V] [instSpace : NormedSpace ℝ V]
  {ι : Type*} [instIndex : Fintype ι] [instDec : DecidableEq ι]

theorem exists_affineLinear_integerMatrix (G : Subgroup (V ≃ᵃⁱ[ℝ] V))
    [instH : Finite (affineLinearHom.comp G.subtype).range] (b : Basis ι ℝ V)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G)
    (γ : G) (hpos : 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap) :
    ∃ A : Matrix ι ι ℤ,
      A.map (Int.castRingHom ℝ) =
        LinearMap.toMatrix b b γ.val.linearIsometryEquiv.toLinearMap ∧
      A.det = 1 ∧ ∃ z : ℤ, LinearMap.trace ℝ V γ.val.linearIsometryEquiv.toLinearMap = z := by
  classical
  let A : V ≃ₗᵢ[ℝ] V := γ.val.linearIsometryEquiv
  have hfin : IsOfFinOrder A := by
    let r := (affineLinearHom.comp G.subtype).rangeRestrict
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨orderOf (r γ), orderOf_pos (r γ),
        congrArg Subtype.val (pow_orderOf_eq_one (r γ))⟩
  have hmap : Set.MapsTo A (affineTranslationModule G) (affineTranslationModule G) :=
    fun _ hv => affineTranslationModule_linear_mem G γ hv
  have hposA : 0 < LinearMap.det A.toLinearMap := by simpa [A] using hpos
  simpa [A] using
    DifferentialGeometry.Geometry.Affine.exists_intMatrix_of_finite_latticeIsometry
      b (affineTranslationModule G) hb.symm A hmap hfin hposA

end DifferentialGeometry.Geometry.FlatSurface
