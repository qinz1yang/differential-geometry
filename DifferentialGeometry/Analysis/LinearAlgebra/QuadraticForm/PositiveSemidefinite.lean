module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

theorem BilinForm.IsPosSemidef.apply_eq_zero_of_apply_self_eq_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosSemidef) {v : E}
    (hv : B v v = 0) (w : E) : B v w = 0 := by
  classical
  set c : ℝ := B v w with hcdef
  set q : ℝ := B w w with hqdef
  have hq : 0 ≤ q := hB.isNonneg.nonneg w
  by_contra hc
  have hcne : c ≠ 0 := hc
  set a : ℝ := -c / (q + 1) with hadef
  have hden : q + 1 ≠ 0 := by linarith
  have hquad : B (v + a • w) (v + a • w) = 2 * a * c + a * a * q := by
    have hexp : B (v + a • w) (v + a • w) =
        B v v + a * B v w + a * B w v + a * a * B w w := by
      have h1 : B (v + a • w) = B v + a • B w := by rw [map_add, map_smul]
      rw [h1]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
      ring
    rw [hexp, hv, hB.isSymm.eq w v, hcdef, hqdef]
    ring
  have hnonneg : 0 ≤ 2 * a * c + a * a * q := by
    rw [← hquad]
    exact hB.isNonneg.nonneg (v + a • w)
  have hcalc : 2 * a * c + a * a * q =
      -(c * c) * (q + 2) / ((q + 1) * (q + 1)) := by
    rw [hadef]
    field_simp
    ring
  have hc2 : 0 < c * c := mul_self_pos.mpr hcne
  have hq2 : 0 < q + 2 := by linarith
  have hden2 : 0 < (q + 1) * (q + 1) := by
    have hpos : 0 < q + 1 := by linarith
    exact mul_pos hpos hpos
  have hneg : -(c * c) * (q + 2) / ((q + 1) * (q + 1)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc2) hq2) hden2
  rw [hcalc] at hnonneg
  exact not_le_of_gt hneg hnonneg

end
