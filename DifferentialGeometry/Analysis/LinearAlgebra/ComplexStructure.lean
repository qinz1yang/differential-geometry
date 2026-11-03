module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

theorem not_exists_comp_self_eq_neg_id_of_odd_finrank {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (hodd : Odd (Module.finrank ℝ V)) :
    ¬ ∃ A : V →ₗ[ℝ] V, A.comp A = -1 := by
  rintro ⟨A, hA⟩
  have hdet := congrArg LinearMap.det hA
  have hneg : (-1 : V →ₗ[ℝ] V) = (-1 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V) := by
    ext v
    simp
  rw [LinearMap.det_comp, hneg, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
  rw [hodd.neg_one_pow] at hdet
  nlinarith [sq_nonneg (LinearMap.det A)]
