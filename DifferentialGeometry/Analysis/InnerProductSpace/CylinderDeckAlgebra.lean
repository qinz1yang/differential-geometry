module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Analysis.InnerProductSpace.OrthogonalInvolution

@[expose] public section

section

set_option autoImplicit false

theorem not_exists_comp_self_eq_neg_id_of_odd_finrank {V : Type*} [AddCommGroup V]
    [Module ℝ V] (hodd : Odd (Module.finrank ℝ V)) :
    ¬ ∃ A : V →ₗ[ℝ] V, A.comp A = -1 := by
  rintro ⟨A, hA⟩
  have hdet := congrArg LinearMap.det hA
  have hneg : (-1 : V →ₗ[ℝ] V) = (-1 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V) := by
    ext v
    simp
  rw [LinearMap.det_comp, hneg, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
  rw [hodd.neg_one_pow] at hdet
  nlinarith [sq_nonneg (LinearMap.det A)]
end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

local notation "CylinderAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : CylinderAmbient) 1

theorem cylinderDeck_involution_eq_neg_of_sphere_free
    (A : CylinderAmbient ≃ₗᵢ[ℝ] CylinderAmbient)
    (hinvolution : Function.Involutive (A : CylinderAmbient → CylinderAmbient))
    (hfree : ∀ y : SphereTwo, A (y : CylinderAmbient) ≠ (y : CylinderAmbient)) :
    A = LinearIsometryEquiv.neg ℝ := by
  refine LinearIsometryEquiv.eq_neg_of_involutive_of_forall_unit_ne A ?_ ?_
  · intro y _
    exact hinvolution y
  · intro y hy
    exact hfree ⟨y, by simpa only [Metric.mem_sphere, dist_zero_right] using hy⟩

theorem cylinderDeck_not_square_neg
    (A : CylinderAmbient ≃ₗᵢ[ℝ] CylinderAmbient) :
    ¬ ∀ v : CylinderAmbient, A (A v) = -v := by
  intro hsquare
  refine not_exists_comp_self_eq_neg_id_of_odd_finrank (V := CylinderAmbient) ?_
    ⟨A.toLinearEquiv.toLinearMap, ?_⟩
  · rw [finrank_euclideanSpace_fin]
    exact ⟨1, by norm_num⟩
  · apply LinearMap.ext
    intro v
    change A (A v) = -v
    simpa using hsquare v

theorem cylinderDeck_reflection_eq_neg_of_free
    (A : CylinderAmbient ≃ₗᵢ[ℝ] CylinderAmbient)
    (hsquare : Function.Involutive (A : CylinderAmbient → CylinderAmbient) ∨
      ∀ v : CylinderAmbient, A (A v) = -v)
    (hfree : ∀ p : SphereTwo × ℝ,
      (A (p.1 : CylinderAmbient), -p.2) ≠ ((p.1 : CylinderAmbient), p.2)) :
    A = LinearIsometryEquiv.neg ℝ := by
  have hinvolution : Function.Involutive (A : CylinderAmbient → CylinderAmbient) :=
    hsquare.resolve_right (cylinderDeck_not_square_neg A)
  apply LinearIsometryEquiv.eq_neg_of_involutive_of_forall_unit_ne A
  · intro y _
    exact hinvolution y
  · intro y hy hfix
    exact hfree (⟨y, by simpa only [Metric.mem_sphere, dist_zero_right] using hy⟩, 0)
      (Prod.ext hfix (neg_zero : -(0 : ℝ) = 0))

theorem cylinderDeck_antipodal_comp_reflection_fixes_central
    (A : CylinderAmbient ≃ₗᵢ[ℝ] CylinderAmbient)
    (hsquare : Function.Involutive (A : CylinderAmbient → CylinderAmbient) ∨
      ∀ v : CylinderAmbient, A (A v) = -v)
    (hfree : ∀ p : SphereTwo × ℝ,
      (A (p.1 : CylinderAmbient), -p.2) ≠ ((p.1 : CylinderAmbient), p.2))
    (y : SphereTwo) :
    ((fun p : CylinderAmbient × ℝ => (-p.1, p.2)) ∘
      (fun p : CylinderAmbient × ℝ => (A p.1, -p.2)))
        ((y : CylinderAmbient), 0) = ((y : CylinderAmbient), 0) := by
  have hA := cylinderDeck_reflection_eq_neg_of_free A hsquare hfree
  change (-A (y : CylinderAmbient), -(0 : ℝ)) = ((y : CylinderAmbient), 0)
  rw [hA]
  simp only [LinearIsometryEquiv.coe_neg, neg_neg, neg_zero]

end DifferentialGeometry.Analysis.InnerProductSpace

end
