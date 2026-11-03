module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem twoByTwo_det_nonneg_of_posSemidef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : LinearMap.BilinForm ℝ V)
    (hsym : ∀ v w, A v w = A w v)
    (hpsd : ∀ v, 0 ≤ A v v)
    (e1 e2 : V) :
    0 ≤ A e1 e1 * A e2 e2 - A e1 e2 ^ 2 := by
  set a : ℝ := A e1 e1 with ha
  set b : ℝ := A e2 e2 with hbdef
  set c : ℝ := A e1 e2 with hcdef
  have hb : 0 ≤ b := by
    rw [hbdef]
    exact hpsd e2
  have ha_nonneg : 0 ≤ a := by
    rw [ha]
    exact hpsd e1
  have ha' : A e1 e1 = a := ha.symm
  have hb' : A e2 e2 = b := hbdef.symm
  have hc' : A e1 e2 = c := hcdef.symm
  by_cases ha0 : a = 0
  · have h11 : A e1 e1 = 0 := by simpa [ha] using ha0
    have h21 : A e2 e1 = c := by
      simpa [hcdef] using hsym e2 e1
    by_cases hc0 : c = 0
    · simp [ha0, hc0]
    · have hc : c ≠ 0 := hc0
      let t : ℝ := -(b + 1) / c
      have hw : 0 ≤ A (e2 + t • e1) (e2 + t • e1) := hpsd _
      have hquad : A (e2 + t • e1) (e2 + t • e1) = b + 2 * t * c := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, h21, h11, hb', hc']
        ring
      have hlt : b + 2 * t * c < 0 := by
        dsimp [t]
        field_simp [hc]
        ring_nf
        nlinarith
      nlinarith [hw, hquad, hlt]
  · have hpos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
    have h21 : A e2 e1 = c := by
      simpa [hcdef] using hsym e2 e1
    have hw : 0 ≤ A ((-c) • e1 + a • e2) ((-c) • e1 + a • e2) := hpsd _
    have hquad : A ((-c) • e1 + a • e2) ((-c) • e1 + a • e2) =
        a * (a * b - c ^ 2) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, h21, ha', hb', hc']
      ring
    have hx : 0 ≤ a * (a * b - c ^ 2) := by
      rw [hquad] at hw
      exact hw
    have hx2 : 0 ≤ (a * (a * b - c ^ 2)) * a⁻¹ :=
      mul_nonneg hx (inv_nonneg.mpr hpos.le)
    have hcancel : (a * (a * b - c ^ 2)) * a⁻¹ = a * b - c ^ 2 := by
      field_simp [ha0]
    rw [hcancel] at hx2
    simpa [ha', hb', hc'] using hx2

end DifferentialGeometry.Analysis.InnerProductSpace
