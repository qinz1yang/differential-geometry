module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem exists_linearMap_eq_one_of_surjective_of_bijective_zsmul
    {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) (hsurj : Function.Surjective f)
    {a : A} {b : B} {k : ℤ} (hmap : f a = k • b)
    (ha : Function.Bijective (fun z : ℤ => z • a))
    (hb : Function.Bijective (fun z : ℤ => z • b)) :
    ∃ φ : B →ₗ[ℤ] ℤ, φ (f a) = 1 := by
  let F : ℤ →+ B :=
    { toFun := fun z : ℤ => z • b
      map_zero' := zero_zsmul b
      map_add' := fun z w => add_zsmul b z w }
  let E : ℤ ≃ₗ[ℤ] B := (AddEquiv.ofBijective F hb).toIntLinearEquiv
  have hE1 : E (1 : ℤ) = b := by
    change F 1 = b
    exact one_smul ℤ b
  have he : E.symm b = 1 := by
    rw [← hE1, LinearEquiv.symm_apply_apply]
  obtain ⟨x, hx⟩ := hsurj b
  obtain ⟨m, hm⟩ := ha.2 x
  have hbm : b = (m * k) • b := by
    calc b = f x := hx.symm
      _ = f (m • a) := by rw [← hm]
      _ = m • f a := by rw [map_zsmul]
      _ = m • (k • b) := by rw [hmap]
      _ = (m * k) • b := by rw [← smul_smul]
  have hmk : m * k = 1 := by
    have h := congrArg E.symm hbm
    simp only [map_zsmul, he, smul_eq_mul, mul_one] at h
    exact h.symm
  have hunit : IsUnit k := isUnit_iff_exists_inv.mpr ⟨m, by rw [mul_comm]; exact hmk⟩
  have hkk : k * k = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> rw [h] <;> norm_num
  let ψ : B →ₗ[ℤ] ℤ := E.symm
  have hψb : ψ b = 1 := he
  have hψa : ψ (f a) = k := by
    rw [hmap, map_zsmul, hψb, smul_eq_mul, mul_one]
  refine ⟨k • ψ, ?_⟩
  rw [LinearMap.smul_apply, hψa, smul_eq_mul]
  exact hkk

end DifferentialGeometry.Topology
