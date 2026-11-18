module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Function Set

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

theorem injective_convex_of_triangular {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (h10 : L (1, 0) = (1, 0)) (hpos : 0 < (L (0, 1)).2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective ((1 - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + t • L) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) :=
    Prod.ext (by simp) (by simp)
  have hLv : L v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • L (0, 1) := by
    rw [hv', map_add, map_smul, map_smul, h10]
    simp
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, hLv] at hv
  have h2 := congrArg Prod.snd hv
  have h1 := congrArg Prod.fst hv
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_zero, zero_add] at h2
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_one] at h1
  have hc : 0 < (1 - t) + t * (L (0, 1)).2 := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h hpos, ht.2]
  have hv2 : v.2 = 0 := by
    have : v.2 * ((1 - t) + t * (L (0, 1)).2) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  have hv1 : v.1 = 0 := by
    rw [hv2] at h1
    simp only [zero_mul, add_zero] at h1
    linear_combination h1
  exact Prod.ext hv1 hv2

end DifferentialGeometry.Analysis
