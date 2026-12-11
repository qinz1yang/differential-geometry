module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace DifferentialGeometry.Analysis.Integration.Interval

theorem interval_integral_sin_sq_mul_ge {L K : ℝ} (hL : 0 < L) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 L)
    (hK : ∀ t ∈ Set.Icc 0 L, K ≤ q t) :
    K * (L / 2) ≤ ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * q t := by
  have hL0 : (0 : ℝ) ≤ L := hL.le
  have hsin_cont : Continuous (fun t : ℝ => Real.sin (Real.pi * t / L) ^ 2) := by
    fun_prop
  have hqmul : IntervalIntegrable
      (fun t : ℝ => Real.sin (Real.pi * t / L) ^ 2 * q t) volume 0 L :=
    hq.continuousOn_mul hsin_cont.continuousOn
  have hqK : IntervalIntegrable
      (fun t : ℝ => Real.sin (Real.pi * t / L) ^ 2 * K) volume 0 L :=
    (hsin_cont.intervalIntegrable 0 L).mul_const K
  have hmono :
      (∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * K) ≤
        ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * q t :=
    intervalIntegral.integral_mono_on hL0 hqK hqmul
      (fun t ht => mul_le_mul_of_nonneg_left (hK t ht) (sq_nonneg _))
  have hsin : ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 = L / 2 := by
    have hpi : (Real.pi / L) ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
    have hfun : (fun t : ℝ => Real.sin (Real.pi * t / L) ^ 2) =
        (fun t : ℝ => (fun x : ℝ => Real.sin x ^ 2) ((Real.pi / L) * t)) := by
      funext t
      congr 2
      field_simp
    rw [hfun,
      intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x ^ 2) hpi]
    have hb : (Real.pi / L) * L = Real.pi := by field_simp
    rw [mul_zero, hb, integral_sin_sq]
    rw [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi, smul_eq_mul]
    field_simp
    ring
  calc
    K * (L / 2) = ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * K := by
      rw [intervalIntegral.integral_mul_const, hsin]
      ring
    _ ≤ ∫ t in (0 : ℝ)..L, Real.sin (Real.pi * t / L) ^ 2 * q t := hmono

end DifferentialGeometry.Analysis.Integration.Interval

end
