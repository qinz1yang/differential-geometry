module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

def polynomialAbsorptionBound (a b c d : Real) : Real :=
  max 1 (max (4 * a / c) (max (4 * b / c) (4 * d / c))) ^ 2

theorem one_le_polynomialAbsorptionBound (a b c d : Real) :
    1 ≤ polynomialAbsorptionBound a b c d := by
  have h1 : (1 : Real) ≤ max 1 (max (4 * a / c) (max (4 * b / c) (4 * d / c))) :=
    le_max_left _ _
  unfold polynomialAbsorptionBound
  nlinarith

theorem le_polynomialAbsorptionBound_of_quadratic_le {a b c d z : Real}
    (hz : 0 ≤ z) (hc : 0 < c)
    (hineq : c * z ^ 2 ≤ a * z ^ ((3 : Real) / 2) + b * z + d) :
    z ≤ polynomialAbsorptionBound a b c d := by
  have hcne : c ≠ 0 := ne_of_gt hc
  set Z : Real := max 1 (max (4 * a / c) (max (4 * b / c) (4 * d / c))) with hZdef
  have hZ1 : (1 : Real) ≤ Z := le_max_left _ _
  have hZa : 4 * a / c ≤ Z := le_trans (le_max_left _ _) (le_max_right _ _)
  have hZb : 4 * b / c ≤ Z :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hZd : 4 * d / c ≤ Z :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have ha' : 4 * a ≤ Z * c := by
    have h1 : 4 * a / c * c ≤ Z * c := mul_le_mul_of_nonneg_right hZa hc.le
    rwa [div_mul_cancel₀ (4 * a) hcne] at h1
  have hb' : 4 * b ≤ Z * c := by
    have h1 : 4 * b / c * c ≤ Z * c := mul_le_mul_of_nonneg_right hZb hc.le
    rwa [div_mul_cancel₀ (4 * b) hcne] at h1
  have hd' : 4 * d ≤ Z * c := by
    have h1 : 4 * d / c * c ≤ Z * c := mul_le_mul_of_nonneg_right hZd hc.le
    rwa [div_mul_cancel₀ (4 * d) hcne] at h1
  have hgoal : z ≤ Z ^ 2 := by
    by_contra hcon
    push Not at hcon
    set s : Real := Real.sqrt z with hsdef
    have hs0 : 0 ≤ s := Real.sqrt_nonneg z
    have hs2 : s ^ 2 = z := Real.sq_sqrt hz
    have hpow : z ^ ((3 : Real) / 2) = s ^ 3 := by
      have h1 : z = s ^ (2 : Nat) := hs2.symm
      rw [h1, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0]
      norm_num
    have hZlt : Z ^ 2 < s ^ 2 := by rw [hs2]; exact hcon
    have hsZ : Z < s := by
      by_contra hcon2
      push Not at hcon2
      have hsq : s * s ≤ Z * Z := mul_self_le_mul_self hs0 hcon2
      nlinarith
    have hs1 : (1 : Real) ≤ s := le_trans hZ1 hsZ.le
    have hspos : (0 : Real) < s := lt_of_lt_of_le one_pos hs1
    have hsm1 : (0 : Real) ≤ s - 1 := sub_nonneg.mpr hs1
    have h12 : s ≤ s ^ 2 := by nlinarith [mul_nonneg hspos.le hsm1]
    have h23 : s ^ 2 ≤ s ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hspos.le hspos.le) hsm1]
    have h34 : s ^ 3 ≤ s ^ 4 := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hspos.le hspos.le) hspos.le) hsm1]
    have hs4 : (1 : Real) ≤ s ^ 4 := by linarith
    have hs2nn : (0 : Real) ≤ s ^ 2 := sq_nonneg s
    have hs3nn : (0 : Real) ≤ s ^ 3 := le_trans hs2nn h23
    have hZs : Z * c ≤ s * c := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsZ.le) hc.le]
    have ha2 : a ≤ c * s / 4 := by linarith
    have hb2 : b ≤ c * s / 4 := by linarith
    have hd2 : d ≤ c * s / 4 := by linarith
    have e1 : a * s ^ 3 ≤ c / 4 * s ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right ha2 hs3nn]
    have e2 : b * s ^ 2 ≤ c / 4 * s ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right hb2 hs2nn,
        mul_nonneg hc.le (sub_nonneg.mpr h34)]
    have e3 : d ≤ c / 4 * s ^ 4 := by
      linarith [mul_nonneg hc.le
        (sub_nonneg.mpr (le_trans (le_trans h12 h23) h34))]
    have hineq' : c * s ^ 4 ≤ a * s ^ 3 + b * s ^ 2 + d := by
      have ea : c * s ^ 4 = c * z ^ 2 := by rw [← hs2]; ring
      have eb : b * s ^ 2 = b * z := by rw [hs2]
      rw [ea, eb, ← hpow]
      exact hineq
    linarith [hineq', e1, e2, e3,
      mul_pos hc (lt_of_lt_of_le zero_lt_one hs4)]
  calc z ≤ Z ^ 2 := hgoal
    _ = polynomialAbsorptionBound a b c d := by rw [hZdef, polynomialAbsorptionBound]

theorem polynomialAbsorptionBound_mono {a a' b b' c e e' : Real} (hc : 0 < c)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') :
    polynomialAbsorptionBound a b c e ≤ polynomialAbsorptionBound a' b' c e' := by
  have hmono : ∀ u v : Real, u ≤ v → 4 * u / c ≤ 4 * v / c := by
    intro u v huv
    exact div_le_div_of_nonneg_right (by linarith) hc.le
  have hinner : max 1 (max (4 * a / c) (max (4 * b / c) (4 * e / c))) ≤
      max 1 (max (4 * a' / c) (max (4 * b' / c) (4 * e' / c))) :=
    max_le_max le_rfl
      (max_le_max (hmono a a' ha) (max_le_max (hmono b b' hb) (hmono e e' he)))
  have h0 : (0 : Real) ≤ max 1 (max (4 * a / c) (max (4 * b / c) (4 * e / c))) :=
    le_trans zero_le_one (le_max_left _ _)
  unfold polynomialAbsorptionBound
  rw [pow_two, pow_two]
  exact mul_self_le_mul_self h0 hinner

end DifferentialGeometry.Analysis
