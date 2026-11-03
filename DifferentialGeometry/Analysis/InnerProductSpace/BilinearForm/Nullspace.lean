module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace BilinForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem quadratic_eq_zero_iff_mem_ker
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsym : ∀ v w, B v w = B w v)
    (hpsd : ∀ v, 0 ≤ B v v) (v : E) :
    B v v = 0 ↔ v ∈ LinearMap.ker B := by
  constructor
  · intro hv
    rw [LinearMap.mem_ker]
    ext w
    let c : ℝ := B v w
    let q : ℝ := B w w
    have hq : 0 ≤ q := hpsd w
    by_contra hc
    let a : ℝ := -c / (q + 1)
    have hden_pos : 0 < q + 1 := by linarith
    have hden_ne : q + 1 ≠ 0 := ne_of_gt hden_pos
    have hpos := hpsd (v + a • w)
    have hquad :
        B (v + a • w) (v + a • w) = 2 * a * c + a * a * q := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hv, zero_add]
      rw [← hsym v w]
      simp [c, q]
      ring
    have hnonneg : 0 ≤ 2 * a * c + a * a * q := by
      rw [hquad] at hpos
      exact hpos
    have hcalc : 2 * a * c + a * a * q =
        - (c * c) * (q + 2) / ((q + 1) * (q + 1)) := by
      subst a
      field_simp [hden_ne]
      ring
    have hc_sq_pos : 0 < c * c := mul_self_pos.mpr hc
    have hq2_pos : 0 < q + 2 := by linarith
    have hden_sq_pos : 0 < (q + 1) * (q + 1) := mul_pos hden_pos hden_pos
    have hneg : - (c * c) * (q + 2) / ((q + 1) * (q + 1)) < 0 := by
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc_sq_pos) hq2_pos) hden_sq_pos
    exact not_le_of_gt (by simpa [hcalc] using hneg) hnonneg
  · intro hv
    rw [LinearMap.mem_ker] at hv
    simpa using congrArg (fun L : E →ₗ[ℝ] ℝ => L v) hv

theorem ker_eq_bot_iff_posDef
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsym : ∀ v w, B v w = B w v)
    (hpsd : ∀ v, 0 ≤ B v v) :
    LinearMap.ker B = ⊥ ↔ ∀ v, v ≠ 0 → 0 < B v v := by
  constructor
  · intro hker v hv
    have hnonneg := hpsd v
    have hnonzero : B v v ≠ 0 := by
      intro hzero
      have hmem := (quadratic_eq_zero_iff_mem_ker B hsym hpsd v).mp hzero
      rw [hker] at hmem
      have hzero' : v = 0 := by simpa using hmem
      exact hv hzero'
    exact lt_of_le_of_ne hnonneg (Ne.symm hnonzero)
  · intro hpos
    apply le_antisymm
    · intro v hv
      rw [Submodule.mem_bot]
      by_contra hne
      have hp := hpos v hne
      have hzero := (quadratic_eq_zero_iff_mem_ker B hsym hpsd v).mpr hv
      exact ne_of_gt hp hzero
    · exact bot_le

end BilinForm

end
