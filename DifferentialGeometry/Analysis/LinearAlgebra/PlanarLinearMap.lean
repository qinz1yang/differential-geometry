module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Function

namespace DifferentialGeometry.Analysis

theorem injective_of_im_conj_mul_ne_zero {A B : ℂ} (hA : A ≠ 0)
    (h : (starRingEnd ℂ A * B).im ≠ 0) :
    Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight B) := by
  have H : ∀ x y : ℝ, x • A + y • B = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have e : starRingEnd ℂ A * (x • A + y • B) = 0 := by rw [hxy, mul_zero]
    have hi := congrArg Complex.im e
    have hexp : starRingEnd ℂ A * (x • A + y • B) =
        (x * Complex.normSq A : ℝ) + (y : ℂ) * (starRingEnd ℂ A * B) := by
      rw [Complex.real_smul, Complex.real_smul, mul_add]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [hexp] at hi
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add, Complex.zero_im] at hi
    have hy : y = 0 := by
      rcases mul_eq_zero.mp hi with h0 | h0
      · exact h0
      · exact absurd (by rw [Complex.mul_im]; exact h0) h
    rw [hy, zero_smul, add_zero] at hxy
    refine ⟨?_, hy⟩
    rcases smul_eq_zero.mp hxy with h0 | h0
    · exact h0
    · exact absurd h0 hA
  intro p q hpq
  have h0 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight B) (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h0
  obtain ⟨h1, h2⟩ := H _ _ h0
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

end DifferentialGeometry.Analysis
