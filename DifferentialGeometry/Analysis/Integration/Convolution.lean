import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem weighted_cauchy_schwarz {w g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : Continuous w) (hg : Continuous g) (hwpos : ∀ x ∈ Set.Icc a b, 0 ≤ w x) :
    (∫ x in a..b, w x * g x) ^ 2
      ≤ (∫ x in a..b, w x) * ∫ x in a..b, w x * g x ^ 2 := by
  set A : ℝ := ∫ x in a..b, w x * g x ^ 2 with hA
  set B : ℝ := ∫ x in a..b, w x * g x with hB
  set C : ℝ := ∫ x in a..b, w x with hC
  have hquad : ∀ c : ℝ, 0 ≤ C * (c * c) + (-(2 * B)) * c + A := by
    intro c
    have hintegrand : (fun x => w x * (g x - c) ^ 2)
        = fun x => w x * g x ^ 2 + (-(2 * c)) * (w x * g x) + (c * c) * w x := by
      funext x
      ring
    have hexpand : (∫ x in a..b, w x * (g x - c) ^ 2)
        = A + (-(2 * c)) * B + (c * c) * C := by
      rw [hintegrand]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · exact (hw.mul (hg.pow 2)).intervalIntegrable a b
      · exact (continuous_const.mul (hw.mul hg)).intervalIntegrable a b
      · exact ((hw.mul (hg.pow 2)).add
          (continuous_const.mul (hw.mul hg))).intervalIntegrable a b
      · exact (continuous_const.mul hw).intervalIntegrable a b
    have hnonneg : 0 ≤ ∫ x in a..b, w x * (g x - c) ^ 2 := by
      refine intervalIntegral.integral_nonneg hab (fun x hx => ?_)
      exact mul_nonneg (hwpos x hx) (sq_nonneg _)
    rw [hexpand] at hnonneg
    nlinarith [hnonneg]
  have hdiscrim : discrim C (-(2 * B)) A ≤ 0 := discrim_le_zero hquad
  rw [discrim] at hdiscrim
  nlinarith [hdiscrim]

theorem sq_intervalIntegral_exp_mul_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    {c : ℝ → ℝ} (hc : Continuous c) :
    (∫ s in (0 : ℝ)..t, Real.exp (-(lam * (t - s))) * c s) ^ 2 ≤
      t * ∫ s in (0 : ℝ)..t, (c s) ^ 2 := by
  set k : ℝ → ℝ := fun s => Real.exp (-(lam * (t - s))) * c s with hk_def
  have hk_cont : Continuous k := by fun_prop
  have hCS : (∫ s in (0 : ℝ)..t, (1 : ℝ) * k s) ^ 2
      ≤ (∫ s in (0 : ℝ)..t, (1 : ℝ)) * ∫ s in (0 : ℝ)..t, (1 : ℝ) * (k s) ^ 2 :=
    weighted_cauchy_schwarz ht continuous_const hk_cont (fun _ _ => zero_le_one)
  simp only [one_mul] at hCS
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hCS
  have hk_sq_le : ∀ s ∈ Set.Icc (0 : ℝ) t, (k s) ^ 2 ≤ (c s) ^ 2 := by
    intro s hs
    have hexp : Real.exp (-(lam * (t - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hs.2, mul_nonneg hlam (sub_nonneg.mpr hs.2)])
    have hexp_nonneg : 0 ≤ Real.exp (-(lam * (t - s))) := (Real.exp_pos _).le
    rw [hk_def]
    rw [mul_pow]
    have hsq_le_one : Real.exp (-(lam * (t - s))) ^ 2 ≤ 1 := by
      nlinarith [hexp, hexp_nonneg]
    nlinarith [sq_nonneg (c s), hsq_le_one]
  have hk_sq_int : (∫ s in (0 : ℝ)..t, (k s) ^ 2) ≤ ∫ s in (0 : ℝ)..t, (c s) ^ 2 := by
    refine intervalIntegral.integral_mono_on ht ?_ ?_ ?_
    · exact (hk_cont.pow 2).intervalIntegrable 0 t
    · exact (hc.pow 2).intervalIntegrable 0 t
    · exact hk_sq_le
  have ht_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (k s) ^ 2 :=
    intervalIntegral.integral_nonneg ht (fun s _ => sq_nonneg _)
  calc (∫ s in (0 : ℝ)..t, Real.exp (-(lam * (t - s))) * c s) ^ 2
      = (∫ s in (0 : ℝ)..t, k s) ^ 2 := by rw [hk_def]
    _ ≤ t * ∫ s in (0 : ℝ)..t, (k s) ^ 2 := hCS
    _ ≤ t * ∫ s in (0 : ℝ)..t, (c s) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hk_sq_int ht

end DifferentialGeometry.Analysis
