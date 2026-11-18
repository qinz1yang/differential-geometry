module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Data.Set.Operations
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

private theorem eq_of_saddle_invariants_zero {y z : Fin 2 → ℝ}
    (hq : (y 1 ^ 2 - y 0 ^ 2) / 2 = (z 1 ^ 2 - z 0 ^ 2) / 2)
    (hk : y 0 * y 1 = z 0 * z 1) (h : 0 < y 0 * z 0) : y = z := by
  have hq' : y 1 ^ 2 - y 0 ^ 2 = z 1 ^ 2 - z 0 ^ 2 := by linarith
  have hk2 : y 0 ^ 2 * y 1 ^ 2 = z 0 ^ 2 * z 1 ^ 2 := by
    rw [← mul_pow, ← mul_pow, hk]
  have hprod : (y 0 ^ 2 - z 0 ^ 2) * (y 0 ^ 2 + z 1 ^ 2) = 0 := by
    linear_combination hk2 - y 0 ^ 2 * hq'
  have hy0 : y 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact lt_irrefl 0 h
  have hpos : 0 < y 0 ^ 2 + z 1 ^ 2 := by positivity
  have hsq : y 0 ^ 2 = z 0 ^ 2 := by
    have := (mul_eq_zero.mp hprod).resolve_right hpos.ne'
    linarith
  have h0 : y 0 = z 0 := by
    have hsum : 0 < (y 0 + z 0) ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (z 0)]
    have hd : (y 0 - z 0) * (y 0 + z 0) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hd with hd | hd
    · linarith
    · rw [hd] at hsum
      norm_num at hsum
  have h1 : y 1 = z 1 := by
    rw [← h0] at hk
    exact mul_left_cancel₀ hy0 hk
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem eq_of_saddle_invariants_one {y z : Fin 2 → ℝ}
    (hq : (y 1 ^ 2 - y 0 ^ 2) / 2 = (z 1 ^ 2 - z 0 ^ 2) / 2)
    (hk : y 0 * y 1 = z 0 * z 1) (h : 0 < y 1 * z 1) : y = z := by
  have hq' : y 1 ^ 2 - y 0 ^ 2 = z 1 ^ 2 - z 0 ^ 2 := by linarith
  have hk2 : y 0 ^ 2 * y 1 ^ 2 = z 0 ^ 2 * z 1 ^ 2 := by
    rw [← mul_pow, ← mul_pow, hk]
  have hprod : (y 1 ^ 2 - z 1 ^ 2) * (y 1 ^ 2 + z 0 ^ 2) = 0 := by
    linear_combination hk2 + y 1 ^ 2 * hq'
  have hy1 : y 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact lt_irrefl 0 h
  have hpos : 0 < y 1 ^ 2 + z 0 ^ 2 := by positivity
  have hsq : y 1 ^ 2 = z 1 ^ 2 := by
    have := (mul_eq_zero.mp hprod).resolve_right hpos.ne'
    linarith
  have h1 : y 1 = z 1 := by
    have hsum : 0 < (y 1 + z 1) ^ 2 := by nlinarith [sq_nonneg (y 1), sq_nonneg (z 1)]
    have hd : (y 1 - z 1) * (y 1 + z 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hd with hd | hd
    · linarith
    · rw [hd] at hsum
      norm_num at hsum
  have h0 : y 0 = z 0 := by
    rw [← h1, mul_comm (y 0), mul_comm (z 0)] at hk
    exact mul_left_cancel₀ hy1 hk
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem starConvex_saddle_cross :
    StarConvex ℝ 0 {z : ℂ | |z.re ^ 2 - z.im ^ 2| ≤ 1 ∧ ‖z‖ ≤ 2} := by
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add, Set.mem_ofPred_eq]
  have hb1 : b ≤ 1 := by linarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · have he : (b • z).re ^ 2 - (b • z).im ^ 2 = b ^ 2 * (z.re ^ 2 - z.im ^ 2) := by
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg b)]
    nlinarith [hz.1, abs_nonneg (z.re ^ 2 - z.im ^ 2)]
  · rw [norm_smul, Real.norm_of_nonneg hb]
    nlinarith [hz.2, norm_nonneg z]

theorem injOn_saddle_invariants (i : Fin 2) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    Set.InjOn (fun y : Fin 2 → ℝ => (((y 1) ^ 2 - (y 0) ^ 2) / 2, y 0 * y 1))
      {y | 0 < s * y i} := by
  intro y hy z hz heq
  have hq : (y 1 ^ 2 - y 0 ^ 2) / 2 = (z 1 ^ 2 - z 0 ^ 2) / 2 :=
    congrArg Prod.fst heq
  have hk : y 0 * y 1 = z 0 * z 1 := congrArg Prod.snd heq
  have hprod : 0 < y i * z i := by
    rcases hs with rfl | rfl
    · have hy' : 0 < y i := by simpa using hy
      have hz' : 0 < z i := by simpa using hz
      simpa using mul_pos hy' hz'
    · have hy' : y i < 0 := by simpa using hy
      have hz' : z i < 0 := by simpa using hz
      exact mul_pos_of_neg_of_neg hy' hz'
  fin_cases i
  · exact eq_of_saddle_invariants_zero hq hk (by simpa using hprod)
  · exact eq_of_saddle_invariants_one hq hk (by simpa using hprod)

end DifferentialGeometry.Geometry
