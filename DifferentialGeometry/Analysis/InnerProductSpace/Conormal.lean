module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem gramStress_eq_sqrt_gram_mul_inner_conormal_of_bilinear_form
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (T N V : F) (hT : 0 < B T T)
    (hdet : 0 < B T T * B N N - (B T N) ^ 2) :
    let a := B T T
    let b := B T N
    let J := Real.sqrt (a * B N N - b ^ 2)
    let ν := (Real.sqrt a * J)⁻¹ • (a • N - b • T)
    B ν ν = 1 ∧ B ν T = 0 ∧ 0 < B ν N ∧
      (a * B V N - b * B V T) / J = Real.sqrt a * B V ν := by
  let a := B T T
  let b := B T N
  let Δ := a * B N N - b ^ 2
  let d := Real.sqrt a * Real.sqrt Δ
  let Q := a • N - b • T
  have ha : 0 < a := hT
  have hΔ : 0 < Δ := hdet
  have hd : 0 < d := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hΔ)
  have hd2 : d ^ 2 = a * Δ := by
    dsimp only [d]
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hΔ.le]
  have hNT : B N T = b := hsymm N T
  have hQT : B Q T = 0 := by
    simp only [Q, map_sub, map_smul, sub_apply, smul_apply, hNT, smul_eq_mul]
    ring
  have hQN : B Q N = Δ := by
    simp only [Q, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    change a * B N N - b * b = Δ
    dsimp [Δ]
    ring
  have hQQ : B Q Q = a * Δ := by
    change B Q (a • N - b • T) = a * Δ
    simp only [map_sub, map_smul, hQN, hQT, smul_eq_mul, mul_zero, sub_zero]
  have hJ : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hscale (v : F) : B (d⁻¹ • Q) v = d⁻¹ * B Q v := by
    rw [map_smul, smul_apply, smul_eq_mul]
  have hunit : B (d⁻¹ • Q) (d⁻¹ • Q) = 1 := by
    rw [hscale, map_smul, hQQ, ← hd2]
    simp only [smul_eq_mul]
    field_simp [hd.ne']
  have horth : B (d⁻¹ • Q) T = 0 := by
    rw [hscale, hQT, mul_zero]
  have hpos' : 0 < B (d⁻¹ • Q) N := by
    rw [hscale, hQN]
    exact mul_pos (inv_pos.mpr hd) hΔ
  have hflux : (a * B V N - b * B V T) / Real.sqrt Δ =
      Real.sqrt a * B V (d⁻¹ • Q) := by
    rw [map_smul]
    simp only [Q, map_sub, map_smul, smul_eq_mul]
    dsimp only [d]
    field_simp [(Real.sqrt_pos.mpr ha).ne', hJ]
  refine ⟨hunit, horth, hpos', ?_⟩
  simpa only [a, b, Δ, d, Q] using hflux

theorem gramStress_eq_sqrt_gram_mul_inner_conormal
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T N V : F) (hT : T ≠ 0)
    (hdet : 0 < inner ℝ T T * inner ℝ N N - (inner ℝ T N) ^ 2) :
    let a := inner ℝ T T
    let b := inner ℝ T N
    let J := Real.sqrt (a * inner ℝ N N - b ^ 2)
    let ν := (Real.sqrt a * J)⁻¹ • (a • N - b • T)
    inner ℝ ν ν = 1 ∧ inner ℝ ν T = 0 ∧ 0 < inner ℝ ν N ∧
      (a * inner ℝ V N - b * inner ℝ V T) / J = Real.sqrt a * inner ℝ V ν := by
  let B : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  have hB (v w : F) : B v w = inner ℝ v w := innerSL_apply_apply (𝕜 := ℝ) v w
  have hsymm : ∀ v w, B v w = B w v := by
    intro v w
    rw [hB, hB]
    exact real_inner_comm w v
  have h := gramStress_eq_sqrt_gram_mul_inner_conormal_of_bilinear_form
    B hsymm T N V (by rw [hB]; exact real_inner_self_pos.mpr hT) hdet
  simpa only [hB] using h

end DifferentialGeometry.Analysis.InnerProductSpace
