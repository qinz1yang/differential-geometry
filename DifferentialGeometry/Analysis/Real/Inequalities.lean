module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Real

theorem inv_sq_div_sqrt_two (a : ℝ) : ((a / Real.sqrt 2) ^ 2)⁻¹ = 2 * (a ^ 2)⁻¹ := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv]

theorem le_mul_of_min_le_and_mul_sq_le {rad r c q K : ℝ} (hrad : 0 < rad) (hc : 0 < c)
    (hq : 0 < q) (hlower : min rad (c / Real.sqrt q) ≤ r)
    (hscaled : q * rad ^ 2 ≤ K) :
    rad ≤ max 1 (Real.sqrt K / c) * r := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hcq : 0 < c / Real.sqrt q := div_pos hc hsq
  have hr : 0 < r := (lt_min hrad hcq).trans_le hlower
  rcases le_total rad (c / Real.sqrt q) with h | h
  · rw [min_eq_left h] at hlower
    calc rad ≤ r := hlower
      _ = 1 * r := (one_mul r).symm
      _ ≤ max 1 (Real.sqrt K / c) * r :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  · rw [min_eq_right h] at hlower
    have hroot : Real.sqrt q * rad ≤ Real.sqrt K := by
      have h1 : Real.sqrt (q * rad ^ 2) = Real.sqrt q * rad := by
        rw [Real.sqrt_mul hq.le, Real.sqrt_sq hrad.le]
      rw [← h1]
      exact Real.sqrt_le_sqrt hscaled
    have hrad' : rad ≤ Real.sqrt K / c * (c / Real.sqrt q) := by
      rw [div_mul_div_comm, mul_comm (Real.sqrt K) c, mul_div_mul_left _ _ hc.ne']
      exact (le_div_iff₀ hsq).mpr (by linarith [mul_comm (Real.sqrt q) rad])
    calc rad ≤ Real.sqrt K / c * (c / Real.sqrt q) := hrad'
      _ ≤ Real.sqrt K / c * r :=
        mul_le_mul_of_nonneg_left hlower (div_nonneg (Real.sqrt_nonneg K) hc.le)
      _ ≤ max 1 (Real.sqrt K / c) * r :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le

theorem neg_le_mul_iff_and_mul_le_zero_iff {lam : ℝ} (hlam : 0 < lam) (tau s : ℝ) :
    ((-tau ≤ s * lam ↔ -(tau * lam⁻¹) ≤ s) ∧ (s * lam ≤ 0 ↔ s ≤ 0)) ∧
    ((-tau < s * lam ↔ -(tau * lam⁻¹) < s) ∧ (s * lam < 0 ↔ s < 0)) := by
  have e : -(tau * lam⁻¹) * lam = -tau := by field_simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← e]
    exact mul_le_mul_iff_of_pos_right hlam
  · constructor
    · intro h
      by_contra hc
      have := mul_pos (lt_of_not_ge hc) hlam
      linarith
    · intro h
      nlinarith
  · rw [← e]
    exact mul_lt_mul_iff_of_pos_right hlam
  · constructor
    · intro h
      by_contra hc
      have := mul_nonneg (le_of_not_gt hc) hlam.le
      linarith
    · intro h
      nlinarith

theorem guard_rescale {C C' r r' ν : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') (hC' : 0 ≤ C')
    (hCC : C' * r ≤ C * r') (hν : C * ν ≤ r) : C' * ν ≤ r' := by
  rcases le_or_gt 0 ν with h0 | h0
  · have h1 : C' * r * ν ≤ C * r' * ν := mul_le_mul_of_nonneg_right hCC h0
    have h2 : C * ν * r' ≤ r * r' := mul_le_mul_of_nonneg_right hν hr'
    have h3 : C' * ν * r ≤ r' * r := by nlinarith
    exact le_of_mul_le_mul_right h3 hr
  · exact (mul_nonpos_of_nonneg_of_nonpos hC' h0.le).trans hr'

theorem mul_pow_le_mul_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (5 / 6 : ℝ) * 3 ^ m ≤ (5 / 6 : ℝ) * 3 ^ n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

end DifferentialGeometry.Analysis.Real
