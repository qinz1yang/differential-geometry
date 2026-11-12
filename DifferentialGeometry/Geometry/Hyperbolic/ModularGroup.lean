module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous

@[expose] public section

set_option autoImplicit false

noncomputable section
open UpperHalfPlane Matrix MulAction CongruenceSubgroup
open scoped MatrixGroups UpperHalfPlane

namespace DifferentialGeometry.Geometry.Hyperbolic

theorem det_coe_sl_pos (γ : SL(2, ℤ)) : 0 < (γ : GL (Fin 2) ℝ).det.val := by
  simp

private theorem dvd_of_zmod_eq {a : ℤ} {r : ℤ} (h : ((a : ℤ) : ZMod 4) = (r : ZMod 4)) :
    (4 : ℤ) ∣ a - r := by
  have h' : ((a - r : ℤ) : ZMod 4) = 0 := by push_cast; rw [h, sub_self]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a - r) 4).1 h'

theorem gamma1_four_free {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 4) {z : ℍ} (h : γ • z = z) :
    γ = 1 := by
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem 4 γ).1 hγ
  have ha' : (4 : ℤ) ∣ γ 0 0 - 1 := dvd_of_zmod_eq (r := 1) (by simpa using ha)
  have hd' : (4 : ℤ) ∣ γ 1 1 - 1 := dvd_of_zmod_eq (r := 1) (by simpa using hd)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have hg : 0 < ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact det_coe_sl_pos γ
  by_cases hcen : (γ : GL (Fin 2) ℝ) ∈ Subgroup.center (GL (Fin 2) ℝ)
  · obtain ⟨r, hr⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hcen
    have e (i j : Fin 2) : Matrix.scalar (Fin 2) r i j = ((γ i j : ℤ) : ℝ) := by
      rw [hr]
      simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    have e01 := e 0 1
    have e10 := e 1 0
    have e00 := e 0 0
    have e11 := e 1 1
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.diagonal_apply_eq]
      at e01 e10 e00 e11
    have h01 : γ 0 1 = 0 := by exact_mod_cast e01.symm
    have h10 : γ 1 0 = 0 := by exact_mod_cast e10.symm
    have h0011 : γ 0 0 = γ 1 1 := by exact_mod_cast e00.symm.trans e11
    rw [h01, h0011, zero_mul, sub_zero] at hdet
    have h11 : γ 1 1 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with h1 | h1 <;> omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h0011, h11]
  · have hell := isElliptic_of_exists_smul_eq_self hg hcen ⟨z, h⟩
    have hell' : ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr < 0 := hell
    rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two] at hell'
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.coe_matrix_coe, Matrix.map_apply, Int.coe_castRingHom] at hell'
    have hint : (γ 0 0 + γ 1 1) ^ 2 - 4 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) < 0 := by
      exact_mod_cast hell'
    rw [hdet] at hint
    have hlo : -2 < γ 0 0 + γ 1 1 := by nlinarith
    have hhi : γ 0 0 + γ 1 1 < 2 := by nlinarith
    omega

instance properlyDiscontinuousSMul : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  refine ⟨fun {K L} hK hL => ?_⟩
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hL
  let f : SL(2, ℤ) → 𝒮ℒ := fun γ => ⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, γ, rfl⟩
  have hf : Function.Injective f := fun a b hab =>
    Matrix.SpecialLinearGroup.mapGL_injective (congrArg Subtype.val hab)
  exact (h.preimage hf.injOn).subset fun γ hγ => hγ

end DifferentialGeometry.Geometry.Hyperbolic
