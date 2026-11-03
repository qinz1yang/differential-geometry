module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
public import Mathlib.Tactic.CategoryTheory.Map

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

open Function
open scoped RealInnerProductSpace

theorem isConformalMap_of_comp_of_injective {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (B : ℂ →L[ℝ] F) (A : ℂ →L[ℝ] ℂ)
    (_hB : Function.Injective B) (_hA : Function.Injective A)
    (hBc : IsConformalMap B) (hBAc : IsConformalMap (B.comp A)) :
    IsConformalMap A := by
  rw [isConformalMap_iff] at hBc hBAc ⊢
  obtain ⟨c, hc, hBc⟩ := hBc
  obtain ⟨d, hd, hBAc⟩ := hBAc
  refine ⟨d / c, div_pos hd hc, fun u v => ?_⟩
  have hBA := hBAc u v
  simp only [ContinuousLinearMap.comp_apply] at hBA
  calc
    ⟪A u, A v⟫ = c⁻¹ * ⟪B (A u), B (A v)⟫ := by
      rw [hBc]
      field_simp [hc.ne']
    _ = c⁻¹ * (d * ⟪u, v⟫) := by rw [hBA]
    _ = d / c * ⟪u, v⟫ := by
      field_simp [hc.ne']

private theorem eq_I_mul_or_eq_neg_I_mul {a b : ℂ}
    (horth : a.re * b.re + a.im * b.im = 0)
    (hnorm : a.re ^ 2 + a.im ^ 2 = b.re ^ 2 + b.im ^ 2) :
    b = Complex.I * a ∨ b = -(Complex.I * a) := by
  have hid : ((b.re + a.im) ^ 2 + (b.im - a.re) ^ 2) *
      ((b.re - a.im) ^ 2 + (b.im + a.re) ^ 2) =
      (b.re ^ 2 + b.im ^ 2 - (a.re ^ 2 + a.im ^ 2)) ^ 2 +
        4 * (a.re * b.re + a.im * b.im) ^ 2 := by ring
  rw [horth, hnorm, sub_self] at hid
  norm_num at hid
  rcases hid with h | h
  · left
    have h1 : b.re + a.im = 0 := by
      nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    have h2 : b.im - a.re = 0 := by
      nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    apply Complex.ext <;> simp <;> linarith
  · right
    have h1 : b.re - a.im = 0 := by
      nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    have h2 : b.im + a.re = 0 := by
      nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    apply Complex.ext <;> simp <;> linarith

private theorem clm_apply_eq_re_im (A : ℂ →L[ℝ] ℂ) (v : ℂ) :
    A v = v.re • A 1 + v.im • A Complex.I := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [show (v.re : ℂ) + v.im * Complex.I = v.re • (1 : ℂ) + v.im • Complex.I by
    simp [Complex.real_smul]]
  rw [map_add, map_smul, map_smul]

private theorem isConformalMap_of_orth (A : ℂ →L[ℝ] ℂ) (h1 : A 1 ≠ 0)
    (horth : (A 1).re * (A Complex.I).re + (A 1).im * (A Complex.I).im = 0)
    (hnorm : (A 1).re ^ 2 + (A 1).im ^ 2 = (A Complex.I).re ^ 2 + (A Complex.I).im ^ 2) :
    IsConformalMap A := by
  set a := A 1 with ha
  let map : ℂ →L[ℂ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight a
  have hmap : map ≠ 0 := by
    intro h
    apply h1
    have := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) h
    simpa [map] using this
  rcases eq_I_mul_or_eq_neg_I_mul horth hnorm with hb | hb
  · have hA : A = map.restrictScalars ℝ := by
      ext1 v
      rw [clm_apply_eq_re_im A v, hb]
      simp only [ContinuousLinearMap.coe_restrictScalars', map,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      conv_rhs => rw [← Complex.re_add_im v]
      simp only [Complex.real_smul]
      ring
    rw [hA]
    exact isConformalMap_complex_linear hmap
  · have hA : A = (map.restrictScalars ℝ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
      ext1 v
      rw [clm_apply_eq_re_im A v, hb]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', map, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply]
      conv_rhs => rw [← Complex.re_add_im v]
      simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hA]
    exact isConformalMap_complex_linear_conj hmap

private theorem bilin_expand {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (G : F →L[ℝ] F →L[ℝ] ℝ) {p q : F} (hpq : G p q = 0) (hqp : G q p = 0)
    (hpp : G p p = G q q) (x y x' y' : ℝ) :
    G (x • p + y • q) (x' • p + y' • q) = G p p * (x * x' + y * y') := by
  simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hpq,
    hqp]
  rw [← hpp]
  ring

theorem isConformalMap_of_comp_bilin {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (G : F →L[ℝ] F →L[ℝ] ℝ) (hsymm : ∀ v w, G v w = G w v)
    (hpos : ∀ v, v ≠ 0 → 0 < G v v) (B : ℂ →L[ℝ] F) (A : ℂ →L[ℝ] ℂ)
    (hBi : Function.Injective B) (hAi : Function.Injective A)
    (hB1 : G (B 1) (B Complex.I) = 0) (hB2 : G (B 1) (B 1) = G (B Complex.I) (B Complex.I))
    (hBA1 : G (B (A 1)) (B (A Complex.I)) = 0)
    (hBA2 : G (B (A 1)) (B (A 1)) = G (B (A Complex.I)) (B (A Complex.I))) :
    IsConformalMap A := by
  have hB1' : G (B Complex.I) (B 1) = 0 := by rw [hsymm]; exact hB1
  have hlam : 0 < G (B 1) (B 1) :=
    hpos _ (fun h => one_ne_zero (hBi (h.trans (map_zero B).symm)))
  have hexp : ∀ v w : ℂ, G (B v) (B w) = G (B 1) (B 1) * (v.re * w.re + v.im * w.im) := by
    intro v w
    have hv : B v = v.re • B 1 + v.im • B Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      conv_lhs => rw [← Complex.re_add_im v]
      simp [Complex.real_smul]
    have hw : B w = w.re • B 1 + w.im • B Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      conv_lhs => rw [← Complex.re_add_im w]
      simp [Complex.real_smul]
    rw [hv, hw]
    exact bilin_expand G hB1 hB1' hB2 _ _ _ _
  have h1 : A 1 ≠ 0 := fun h => one_ne_zero (hAi (h.trans (map_zero A).symm))
  rw [hexp (A 1) (A Complex.I)] at hBA1
  rw [hexp (A 1) (A 1), hexp (A Complex.I) (A Complex.I)] at hBA2
  refine isConformalMap_of_orth A h1 ?_ ?_
  · rcases mul_eq_zero.mp hBA1 with h | h
    · exact absurd h hlam.ne'
    · exact h
  · have := mul_left_cancel₀ hlam.ne' hBA2
    nlinarith [this]

end DifferentialGeometry.Analysis.InnerProductSpace
