module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.WeightedDerivativeBound

open Set MeasureTheory intervalIntegral

private def weightedIntegrand (Lm LM s : ℝ) : ℝ :=
  ((8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) + 4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) +
      3 * s ^ ((1 / 4) : ℝ)) * Real.sqrt (Lm + 1) +
    Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)

private def boundMajor : ℝ :=
  (8 + Real.sqrt 3) * 4 + 4 * Real.sqrt 3 * (4 / 3) + 3 * (4 / 5)

private def boundMinor : ℝ := Real.sqrt 3 * 4

private theorem integral_rpow_neg_three_quarters :
    (∫ s in (0 : ℝ)..1, s ^ (-(3 / 4) : ℝ)) = 4 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
  norm_num

private theorem integral_rpow_neg_one_quarter :
    (∫ s in (0 : ℝ)..1, s ^ (-(1 / 4) : ℝ)) = 4 / 3 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4)))]
  norm_num

private theorem integral_rpow_one_quarter :
    (∫ s in (0 : ℝ)..1, s ^ ((1 / 4) : ℝ)) = 4 / 5 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 / 4)))]
  norm_num

private theorem intervalIntegrable_rpow_neg_three_quarters :
    IntervalIntegrable (fun s : ℝ => s ^ (-(3 / 4) : ℝ)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))

private theorem intervalIntegrable_rpow_neg_one_quarter :
    IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 4) : ℝ)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 4))

private theorem intervalIntegrable_rpow_one_quarter :
    IntervalIntegrable (fun s : ℝ => s ^ ((1 / 4) : ℝ)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < (1 / 4))

private theorem integral_weighted_sum :
    (∫ s in (0 : ℝ)..1, ((8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
        4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ))) =
      boundMajor := by
  have h1 : IntervalIntegrable (fun s : ℝ => (8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ))
      volume 0 1 := intervalIntegrable_rpow_neg_three_quarters.const_mul _
  have h2 : IntervalIntegrable (fun s : ℝ => 4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ))
      volume 0 1 := intervalIntegrable_rpow_neg_one_quarter.const_mul _
  have h3 : IntervalIntegrable (fun s : ℝ => 3 * s ^ ((1 / 4) : ℝ)) volume 0 1 :=
    intervalIntegrable_rpow_one_quarter.const_mul _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow_neg_three_quarters,
    integral_rpow_neg_one_quarter, integral_rpow_one_quarter]
  rfl

private theorem integral_weighted_tail {LM : ℝ} :
    (∫ s in (0 : ℝ)..1, Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) =
      boundMinor * Real.sqrt (LM + 1) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_rpow_neg_three_quarters]
  rfl

private theorem integral_weightedIntegrand {Lm LM : ℝ} :
    (∫ s in (0 : ℝ)..1, weightedIntegrand Lm LM s) =
      boundMajor * Real.sqrt (Lm + 1) + boundMinor * Real.sqrt (LM + 1) := by
  have hsum : IntervalIntegrable
      (fun s : ℝ => (8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
        4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) volume 0 1 :=
    ((intervalIntegrable_rpow_neg_three_quarters.const_mul _).add
      (intervalIntegrable_rpow_neg_one_quarter.const_mul _)).add
      (intervalIntegrable_rpow_one_quarter.const_mul _)
  have htail : IntervalIntegrable
      (fun s : ℝ => Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) volume 0 1 :=
    (intervalIntegrable_rpow_neg_three_quarters.const_mul _).mul_const _
  simp only [weightedIntegrand]
  rw [intervalIntegral.integral_add (hsum.mul_const (Real.sqrt (Lm + 1))) htail,
    intervalIntegral.integral_mul_const, integral_weighted_tail,
    integral_weighted_sum]

private theorem intervalIntegrable_weightedIntegrand {Lm LM : ℝ} :
    IntervalIntegrable (weightedIntegrand Lm LM) volume 0 1 := by
  have hsum : IntervalIntegrable
      (fun s : ℝ => (8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) +
        4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) + 3 * s ^ ((1 / 4) : ℝ)) volume 0 1 :=
    ((intervalIntegrable_rpow_neg_three_quarters.const_mul _).add
      (intervalIntegrable_rpow_neg_one_quarter.const_mul _)).add
      (intervalIntegrable_rpow_one_quarter.const_mul _)
  have htail : IntervalIntegrable
      (fun s : ℝ => Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) volume 0 1 :=
    (intervalIntegrable_rpow_neg_three_quarters.const_mul _).mul_const _
  exact (hsum.mul_const (Real.sqrt (Lm + 1))).add htail

private theorem boundMajor_sq_add_boundMinor_sq_le :
    boundMajor ^ 2 + boundMinor ^ 2 ≤ 4608 := by
  have h3lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h3nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hmajor_lt : boundMajor < 54 := by
    dsimp only [boundMajor]
    nlinarith [h3lt, h3nn]
  have hmajor_nn : 0 ≤ boundMajor := by
    dsimp only [boundMajor]
    nlinarith [h3nn]
  have hminor_lt : boundMinor < 7 := by
    dsimp only [boundMinor]
    have h : Real.sqrt 3 < 7 / 4 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 4)]
      norm_num
    nlinarith [h, h3nn]
  have hminor_nn : 0 ≤ boundMinor := by
    dsimp only [boundMinor]
    nlinarith [h3nn]
  nlinarith [hmajor_lt, hmajor_nn, hminor_lt, hminor_nn]

theorem abs_sub_le_integral_of_abs_deriv_le {u v g : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (v s) s)
    (hint : IntervalIntegrable v volume 0 1)
    (hg : IntervalIntegrable g volume 0 1)
    (hbound : ∀ s ∈ Ioo (0 : ℝ) 1, |v s| ≤ g s) :
    |u 1 - u 0| ≤ ∫ s in (0 : ℝ)..1, g s := by
  have hftc : (∫ s in (0 : ℝ)..1, v s) = u 1 - u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint
  have habs : |u 1 - u 0| ≤ ∫ s in (0 : ℝ)..1, |v s| := by
    rw [← hftc]
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := v) (a := 0) (b := 1)
        (by norm_num : (0 : ℝ) ≤ 1)
  exact habs.trans
    (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := 0) (b := 1) (by norm_num)
      hint.abs hg hbound)

theorem abs_sub_le_of_abs_deriv_le_rpow_exponents {u v : ℝ → ℝ}
    {A B C a b c : ℝ} (ha : -1 < a) (hb : -1 < b) (hc : -1 < c)
    (hcont : ContinuousOn u (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (v s) s)
    (hint : IntervalIntegrable v volume 0 1)
    (hbound : ∀ s ∈ Ioo (0 : ℝ) 1, |v s| ≤
      A * s ^ a + B * s ^ b + C * s ^ c) :
    |u 1 - u 0| ≤ A / (a + 1) + B / (b + 1) + C / (c + 1) := by
  have hg : IntervalIntegrable (fun s : ℝ => A * s ^ a + B * s ^ b + C * s ^ c)
      volume 0 1 :=
    (((intervalIntegral.intervalIntegrable_rpow' ha).const_mul A).add
      ((intervalIntegral.intervalIntegrable_rpow' hb).const_mul B)).add
      ((intervalIntegral.intervalIntegrable_rpow' hc).const_mul C)
  have h := abs_sub_le_integral_of_abs_deriv_le hcont hderiv hint hg hbound
  calc
    |u 1 - u 0| ≤ ∫ s in (0 : ℝ)..1, A * s ^ a + B * s ^ b + C * s ^ c := h
    _ = A / (a + 1) + B / (b + 1) + C / (c + 1) := by
      rw [intervalIntegral.integral_add
          (((intervalIntegral.intervalIntegrable_rpow' ha).const_mul A).add
            ((intervalIntegral.intervalIntegrable_rpow' hb).const_mul B))
          ((intervalIntegral.intervalIntegrable_rpow' hc).const_mul C),
        intervalIntegral.integral_add
          ((intervalIntegral.intervalIntegrable_rpow' ha).const_mul A)
          ((intervalIntegral.intervalIntegrable_rpow' hb).const_mul B),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl ha),
        integral_rpow (Or.inl hb), integral_rpow (Or.inl hc)]
      rw [Real.zero_rpow (by linarith : a + 1 ≠ 0),
        Real.zero_rpow (by linarith : b + 1 ≠ 0),
        Real.zero_rpow (by linarith : c + 1 ≠ 0)]
      simp only [Real.one_rpow, sub_zero]
      ring

theorem abs_sub_le_of_abs_deriv_le_rpow {u v : ℝ → ℝ} {Lm LM : ℝ}
    (hcont : ContinuousOn u (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (v s) s)
    (hint : IntervalIntegrable v volume 0 1)
    (hbound : ∀ s ∈ Ioo (0 : ℝ) 1, |v s| ≤
      ((8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) + 4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) +
        3 * s ^ ((1 / 4) : ℝ)) * Real.sqrt (Lm + 1) +
      Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) :
    |u 1 - u 0| ≤
      ((8 + Real.sqrt 3) * 4 + 4 * Real.sqrt 3 * (4 / 3) + 3 * (4 / 5)) *
          Real.sqrt (Lm + 1) +
        (Real.sqrt 3 * 4) * Real.sqrt (LM + 1) := by
  have h := abs_sub_le_of_abs_deriv_le_rpow_exponents
    (A := (8 + Real.sqrt 3) * Real.sqrt (Lm + 1) +
      Real.sqrt 3 * Real.sqrt (LM + 1))
    (B := 4 * Real.sqrt 3 * Real.sqrt (Lm + 1))
    (C := 3 * Real.sqrt (Lm + 1))
    (a := -(3 / 4)) (b := -(1 / 4)) (c := (1 / 4))
    (by norm_num) (by norm_num) (by norm_num) hcont hderiv hint (by
      intro s hs
      convert hbound s hs using 1
      all_goals ring)
  calc
    |u 1 - u 0| ≤
        ((8 + Real.sqrt 3) * Real.sqrt (Lm + 1) +
          Real.sqrt 3 * Real.sqrt (LM + 1)) / (-(3 / 4) + 1) +
          4 * Real.sqrt 3 * Real.sqrt (Lm + 1) / (-(1 / 4) + 1) +
          3 * Real.sqrt (Lm + 1) / ((1 / 4) + 1) := h
    _ = ((8 + Real.sqrt 3) * 4 + 4 * Real.sqrt 3 * (4 / 3) + 3 * (4 / 5)) *
          Real.sqrt (Lm + 1) +
        (Real.sqrt 3 * 4) * Real.sqrt (LM + 1) := by
      ring_nf

theorem sq_sub_sq_le_of_abs_deriv_le_rpow {u v : ℝ → ℝ} {Lm LM : ℝ}
    (hLm : 0 ≤ Lm) (hLM : 0 ≤ LM)
    (hcont : ContinuousOn u (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (v s) s)
    (hint : IntervalIntegrable v volume 0 1)
    (hbound : ∀ s ∈ Ioo (0 : ℝ) 1, |v s| ≤
      ((8 + Real.sqrt 3) * s ^ (-(3 / 4) : ℝ) + 4 * Real.sqrt 3 * s ^ (-(1 / 4) : ℝ) +
        3 * s ^ ((1 / 4) : ℝ)) * Real.sqrt (Lm + 1) +
      Real.sqrt 3 * s ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1)) :
    (u 1 - u 0) ^ 2 ≤ 9216 * (LM + 1 + Lm) := by
  have hle := abs_sub_le_of_abs_deriv_le_rpow hcont hderiv hint hbound
  have hmajor : 0 ≤ boundMajor := by
    dsimp only [boundMajor]
    nlinarith [Real.sqrt_nonneg 3]
  have hminor : 0 ≤ boundMinor := by
    dsimp only [boundMinor]
    nlinarith [Real.sqrt_nonneg 3]
  have hnonneg : 0 ≤ boundMajor * Real.sqrt (Lm + 1) +
      boundMinor * Real.sqrt (LM + 1) :=
    add_nonneg (mul_nonneg hmajor (Real.sqrt_nonneg _))
      (mul_nonneg hminor (Real.sqrt_nonneg _))
  have hsqLm : (Real.sqrt (Lm + 1)) ^ 2 = Lm + 1 := Real.sq_sqrt (by linarith)
  have hsqLM : (Real.sqrt (LM + 1)) ^ 2 = LM + 1 := Real.sq_sqrt (by linarith)
  have hcs : (boundMajor * Real.sqrt (Lm + 1) +
      boundMinor * Real.sqrt (LM + 1)) ^ 2 ≤
      (boundMajor ^ 2 + boundMinor ^ 2) * (LM + Lm + 2) := by
    nlinarith [sq_nonneg (boundMajor * Real.sqrt (LM + 1) -
      boundMinor * Real.sqrt (Lm + 1)), hsqLm, hsqLM]
  have ht : 0 ≤ LM + Lm := by linarith
  have hlast : (boundMajor ^ 2 + boundMinor ^ 2) * (LM + Lm + 2) ≤
      9216 * (LM + 1 + Lm) := by
    have h1 : (boundMajor ^ 2 + boundMinor ^ 2) * (LM + Lm) ≤
        4608 * (LM + Lm) :=
      mul_le_mul_of_nonneg_right boundMajor_sq_add_boundMinor_sq_le ht
    have h2 : (4608 : ℝ) * (LM + Lm) ≤ 9216 * (LM + Lm) := by nlinarith [ht]
    have h3 : (boundMajor ^ 2 + boundMinor ^ 2) * 2 ≤ 9216 := by
      nlinarith [boundMajor_sq_add_boundMinor_sq_le]
    nlinarith [h1, h2, h3]
  calc
    (u 1 - u 0) ^ 2 = |u 1 - u 0| ^ 2 := by rw [sq_abs]
    _ ≤ (boundMajor * Real.sqrt (Lm + 1) +
          boundMinor * Real.sqrt (LM + 1)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ ≤ (boundMajor ^ 2 + boundMinor ^ 2) * (LM + Lm + 2) := hcs
    _ ≤ 9216 * (LM + 1 + Lm) := hlast

end DifferentialGeometry.Analysis.WeightedDerivativeBound

end
