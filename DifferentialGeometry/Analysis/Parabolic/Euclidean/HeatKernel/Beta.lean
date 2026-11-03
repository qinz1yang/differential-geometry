module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Duhamel.Basic
public import DifferentialGeometry.Analysis.SpecialFunctions.Beta
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped Interval
namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

private theorem heatScale12_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    heatScaleHalfInv s = 0 := by
  unfold heatScaleHalfInv
  rw [Real.rpow_def_of_nonpos hs]
  by_cases h0 : s = 0
  · subst s
    norm_num
  · rw [ite_eq_right h0]
    have hcos : Real.cos ((-(1 : ℝ) / 2) * Real.pi) = 0 := by
      rw [show (-(1 : ℝ) / 2) * Real.pi = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two]
    rw [hcos, mul_zero]

private theorem betaIntegral_one_half_re :
    (Complex.betaIntegral ((1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ)).re = 2 := by
  rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num]
  rw [Complex.betaIntegral_eval_one_right
    (by norm_num : 0 < (((1 / 2 : ℝ) : ℂ)).re)]
  norm_num

private theorem betaIntegral_half_re :
    (Complex.betaIntegral ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)).re = Real.pi := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := ((1 / 2 : ℝ) : ℂ)) (t := ((1 / 2 : ℝ) : ℂ))
    (by norm_num) (by norm_num)
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at h
  have hp : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) =
      (Real.pi : ℂ) := by
    rw [← Complex.cpow_add (1 / 2 : ℂ) (1 / 2 : ℂ)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    norm_num
  rw [Complex.Gamma_one_half_eq, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
    Complex.Gamma_one, one_mul, hp] at h
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at ⊢
  rw [← h]
  simp

theorem scale12_int {a : ℝ} :
    ∫ s : ℝ in 0..a, heatScaleHalfInv s = 2 * a ^ (1 / 2 : ℝ) := by
  by_cases ha : 0 < a
  · have hleft : (∫ s : ℝ in 0..a, heatScaleHalfInv s) =
        ∫ s : ℝ in 0..a, (a - s) ^ ((1 : ℝ) - 1) * s ^ ((1 / 2 : ℝ) - 1) := by
      apply intervalIntegral.integral_congr
      intro s _
      unfold heatScaleHalfInv
      norm_num
    rw [hleft]
    rw [DifferentialGeometry.Analysis.SpecialFunctions.integral_betaKernel
      (a := (1 : ℝ)) (b := (1 / 2 : ℝ)) (t := a) ha]
    rw [betaIntegral_one_half_re]
    rw [show (1 : ℝ) + 1 / 2 - 1 = 1 / 2 by norm_num]
    ring
  · have ha' : a ≤ 0 := le_of_not_gt ha
    have hzero : ∀ s ∈ uIcc 0 a, heatScaleHalfInv s = 0 := by
      intro s hs
      rw [uIcc_of_ge ha'] at hs
      exact heatScale12_eq_zero_of_nonpos hs.2
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    have harpow : a ^ (1 / 2 : ℝ) = 0 := by
      rcases lt_or_eq_of_le ha' with hlt | hEq
      · have hcos : Real.cos ((1 / 2 : ℝ) * Real.pi) = 0 := by
          rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
        rw [Real.rpow_def_of_nonpos hlt.le, ite_eq_right hlt.ne, hcos, mul_zero]
      · subst a
        norm_num
    rw [harpow, mul_zero]

def criticalTimeKernel (t s : ℝ) : ℝ :=
  heatScaleHalfInv (t - s) * heatScaleHalfInv s
private theorem heatScale12_nonneg (s : ℝ) : 0 ≤ heatScaleHalfInv s := by
  unfold heatScaleHalfInv
  rcases le_total 0 s with hs | hs
  · exact Real.rpow_nonneg hs _
  · by_cases hs0 : s = 0
    · subst s
      rw [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 2) ≠ 0)]
    · rw [Real.rpow_def_of_nonpos hs, ite_eq_right hs0]
      have hcos : Real.cos ((-(1 : ℝ) / 2) * Real.pi) = 0 := by
        rw [show (-(1 : ℝ) / 2) * Real.pi = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two]
      rw [hcos, mul_zero]
theorem criticalTimeKernel_nonneg (t s : ℝ) : 0 ≤ criticalTimeKernel t s := by
  exact mul_nonneg (heatScale12_nonneg (t - s)) (heatScale12_nonneg s)
theorem criticalTimeKernel_integrable_left {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (criticalTimeKernel t) volume 0 (t / 2) := by
  have hhalf : 0 < t / 2 := by positivity
  have hpow : IntervalIntegrable heatScaleHalfInv volume 0 (t / 2) := by
    unfold heatScaleHalfInv
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcont : ContinuousOn (fun s : ℝ => heatScaleHalfInv (t - s)) [[0, t / 2]] := by
    unfold heatScaleHalfInv
    refine (continuousOn_const.sub continuousOn_id).rpow_const ?_
    intro s hs
    left
    rw [uIcc_of_le hhalf.le] at hs
    exact (by linarith [hs.2, hhalf] : 0 < t - s).ne'
  exact hpow.continuousOn_mul hcont
private theorem criticalTimeKernel_integrable_right {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (criticalTimeKernel t) volume (t / 2) t := by
  have hleft := criticalTimeKernel_integrable_left ht
  have hhalf : t - t / 2 = t / 2 := by ring
  have hraw : IntervalIntegrable
      (fun x : ℝ => heatScaleHalfInv x * heatScaleHalfInv (t - x))
      volume (t / 2) t := by
    simpa only [criticalTimeKernel, hhalf, sub_zero, sub_sub_cancel] using
      hleft.symm.comp_sub_left t
  refine hraw.congr ?_
  intro x _
  unfold criticalTimeKernel
  rw [mul_comm]
theorem criticalTimeKernel_integrable {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (criticalTimeKernel t) volume 0 t := by
  have hleft := criticalTimeKernel_integrable_left ht
  have hright := criticalTimeKernel_integrable_right ht
  exact hleft.trans hright

theorem criticalTimeKernel_integral_right_eq_left {t : ℝ} :
    (∫ s : ℝ in t / 2..t, criticalTimeKernel t s) =
      ∫ s : ℝ in 0..t / 2, criticalTimeKernel t s := by
  have hhalf : t - t / 2 = t / 2 := by ring
  calc
    (∫ s : ℝ in t / 2..t, criticalTimeKernel t s)
        = ∫ s : ℝ in 0..t / 2, criticalTimeKernel t (t - s) := by
      symm
      have hreflect :=
        intervalIntegral.integral_comp_sub_left (f := criticalTimeKernel t)
          (a := 0) (b := t / 2) t
      convert hreflect using 1
      all_goals simp [hhalf]
    _ = ∫ s : ℝ in 0..t / 2, criticalTimeKernel t s := by
      apply intervalIntegral.integral_congr
      intro s _
      change heatScaleHalfInv (t - (t - s)) * heatScaleHalfInv (t - s) =
        heatScaleHalfInv (t - s) * heatScaleHalfInv s
      rw [show t - (t - s) = s by ring, mul_comm]
theorem criticalTimeKernel_integral_left_le {t : ℝ} (ht : 0 < t) :
    (∫ s : ℝ in 0..t / 2, criticalTimeKernel t s) ≤ 2 := by
  have hhalf : 0 < t / 2 := by positivity
  have hleft := criticalTimeKernel_integrable_left ht
  have hpow : IntervalIntegrable heatScaleHalfInv volume 0 (t / 2) := by
    unfold heatScaleHalfInv
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hmajor : IntervalIntegrable
      (fun s : ℝ => heatScaleHalfInv (t / 2) * heatScaleHalfInv s) volume 0 (t / 2) :=
    hpow.const_mul _
  calc
    (∫ s : ℝ in 0..t / 2, criticalTimeKernel t s)
        ≤ ∫ s : ℝ in 0..t / 2, heatScaleHalfInv (t / 2) * heatScaleHalfInv s := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hhalf.le hleft hmajor
      intro s hs
      have hdec : heatScaleHalfInv (t - s) ≤ heatScaleHalfInv (t / 2) := by
        unfold heatScaleHalfInv
        exact Real.rpow_le_rpow_of_nonpos hhalf (by linarith [hs.2]) (by norm_num)
      exact mul_le_mul_of_nonneg_right hdec (heatScale12_nonneg s)
    _ = heatScaleHalfInv (t / 2) * (2 * (t / 2) ^ (1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, scale12_int]
    _ = 2 := by
      unfold heatScaleHalfInv
      calc
        (t / 2) ^ (-(1 : ℝ) / 2) * (2 * (t / 2) ^ (1 / 2 : ℝ))
            = 2 * ((t / 2) ^ (-(1 : ℝ) / 2) * (t / 2) ^ (1 / 2 : ℝ)) := by
          ring
        _ = 2 * (t / 2) ^ (-(1 : ℝ) / 2 + 1 / 2) := by
          rw [Real.rpow_add hhalf]
        _ = 2 := by norm_num

theorem criticalTimeKernel_integral_le {t : ℝ} (ht : 0 < t) :
    (∫ s : ℝ in 0..t, criticalTimeKernel t s) ≤ 4 := by
  have hleft : (∫ s : ℝ in 0..t, criticalTimeKernel t s) =
      ∫ s : ℝ in 0..t,
        (t - s) ^ ((1 / 2 : ℝ) - 1) * s ^ ((1 / 2 : ℝ) - 1) := by
    apply intervalIntegral.integral_congr
    intro s _
    unfold criticalTimeKernel heatScaleHalfInv
    norm_num
  rw [hleft]
  rw [DifferentialGeometry.Analysis.SpecialFunctions.integral_betaKernel
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (t := t) ht]
  rw [betaIntegral_half_re]
  rw [show (1 / 2 : ℝ) + 1 / 2 - 1 = 0 by norm_num, Real.rpow_zero, one_mul]
  exact Real.pi_lt_four.le

theorem criticalTimeKernel_const_mul_integral_le {t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K) :
    (∫ s : ℝ in 0..t, K * criticalTimeKernel t s) ≤ 4 * K := by
  calc
    (∫ s : ℝ in 0..t, K * criticalTimeKernel t s)
        = K * ∫ s : ℝ in 0..t, criticalTimeKernel t s := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ K * 4 := mul_le_mul_of_nonneg_left (criticalTimeKernel_integral_le ht) hK
    _ = 4 * K := by ring

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
