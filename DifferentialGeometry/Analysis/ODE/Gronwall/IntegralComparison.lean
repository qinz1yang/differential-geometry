module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem exists_exp_mul_sub_one_lt (k : ℝ) (hk : 0 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, Real.exp (k * h) - 1 < θ := by
  have hcont : Continuous fun h : ℝ => Real.exp (k * h) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hcont 0 θ hθ
  refine ⟨δ, hδpos, fun h hh => ?_⟩
  have hd : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact hh.2
  have h1 := hδ h hd
  rw [Real.dist_eq, mul_zero, Real.exp_zero] at h1
  have h2 : 0 ≤ Real.exp (k * h) - 1 := by
    have h3 : (1 : ℝ) ≤ Real.exp (k * h) := Real.one_le_exp (mul_nonneg hk hh.1.le)
    linarith
  rwa [abs_of_nonneg h2] at h1

private theorem exp_increment_le (k h delta : ℝ) (hk : 0 ≤ k) (hh : 0 ≤ h) (hdelta : h ≤ delta) :
    Real.exp (k * h) - 1 ≤ k * Real.exp (k * delta) * h := by
  have htan := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(k * h)))
    (Real.exp_pos (k * h)).le
  have hexp : Real.exp (-(k * h)) * Real.exp (k * h) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hexp] at htan
  have hmono : Real.exp (k * h) ≤ Real.exp (k * delta) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdelta hk)
  have hmul := mul_le_mul_of_nonneg_left hmono (mul_nonneg hk hh)
  nlinarith

theorem right_slope_le_of_exp_integral_bound (A J : ℝ → ℝ) {s b k : ℝ} (hk : 0 ≤ k)
    (hJnn : ∀ v ∈ Icc s b, 0 ≤ J v)
    (hJcont : ContinuousOn J (Icc s b))
    (hint : ∀ s' ∈ Icc s b, ∀ u ∈ Icc s' b,
      A u ≤ Real.exp (k * (u - s')) * (A s' + ∫ v in s'..u, J v))
    {t : ℝ} (ht : t ∈ Ico s b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (A (t + h) - A t) / h ≤ k * A t + J t + ε := by
  have htIcc : t ∈ Icc s b := ⟨ht.1, ht.2.le⟩
  have h2pos : 0 < ε / 2 := by linarith
  obtain ⟨δJ, hδJpos, hδJ⟩ :=
    (Metric.continuousWithinAt_iff.mp (hJcont.continuousWithinAt htIcc)) (ε / 2) h2pos
  set P : ℝ := k * |A t| + (J t + ε / 2) with hP
  have hPpos : 0 < P := by
    have h1 : 0 ≤ k * |A t| := mul_nonneg hk (abs_nonneg _)
    have h2 : 0 ≤ J t := hJnn t htIcc
    rw [hP]
    linarith
  obtain ⟨δe, hδepos, hδe⟩ :=
    exists_exp_mul_sub_one_lt k hk (θ := (ε / 2) / P) (div_pos h2pos hPpos)
  refine ⟨min δJ δe, lt_min hδJpos hδepos, fun h hh hb => ?_⟩
  have hh0 : 0 < h := hh.1
  have hhδJ : h < δJ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hhδe : h < δe := lt_of_lt_of_le hh.2 (min_le_right _ _)
  have hth : t ≤ t + h := by linarith
  have htIcc' : t + h ∈ Icc s b := ⟨by linarith [ht.1, hh0], hb⟩
  have hJv : ∀ v ∈ Icc t (t + h), J v ≤ J t + ε / 2 := by
    intro v hv
    have hvIcc : v ∈ Icc s b := ⟨le_trans ht.1 hv.1, le_trans hv.2 hb⟩
    have hd : dist v t < δJ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
      linarith [hv.2]
    have h1 := hδJ (x := v) hvIcc hd
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hintJ : (∫ v in t..t + h, J v) ≤ h * (J t + ε / 2) := by
    have h1 : IntervalIntegrable J volume t (t + h) :=
      (hJcont.mono (Icc_subset_Icc ht.1 hb)).intervalIntegrable_of_Icc hth
    have h2 := intervalIntegral.integral_mono_on hth h1
      (continuous_const.intervalIntegrable (μ := volume) t (t + h)) hJv
    simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] using h2
  have hu := hint t htIcc (t + h) ⟨hth, hb⟩
  rw [add_sub_cancel_left] at hu
  have hstep : A (t + h) ≤ Real.exp (k * h) * (A t + h * (J t + ε / 2)) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith [hintJ]) (Real.exp_nonneg _))
  have hφnn : 0 ≤ Real.exp (k * h) - 1 := by
    have h := Real.one_le_exp (mul_nonneg hk hh0.le)
    linarith
  have hEk : (Real.exp (k * h) - 1) / h ≤ k * Real.exp (k * h) := by
    rw [div_le_iff₀ hh0]
    have h := exp_increment_le k h h hk hh0.le le_rfl
    linarith
  have hkE : k ≤ (Real.exp (k * h) - 1) / h := by
    rw [le_div_iff₀ hh0]
    have h := Real.add_one_le_exp (k * h)
    linarith
  have hEcase : ((Real.exp (k * h) - 1) / h) * A t ≤
      k * A t + k * (Real.exp (k * h) - 1) * |A t| := by
    rcases le_total 0 (A t) with hA | hA
    · have h1 : ((Real.exp (k * h) - 1) / h) * A t ≤
          (k * Real.exp (k * h)) * A t := mul_le_mul_of_nonneg_right hEk hA
      have h2 : (k * Real.exp (k * h)) * A t =
          k * A t + k * (Real.exp (k * h) - 1) * |A t| := by
        rw [abs_of_nonneg hA]
        ring
      linarith [h1, h2.le, h2.ge]
    · have h1 : ((Real.exp (k * h) - 1) / h) * A t ≤ k * A t :=
        mul_le_mul_of_nonpos_right hkE hA
      have h2 : 0 ≤ k * (Real.exp (k * h) - 1) * |A t| := by
        have h3 : 0 ≤ k * (Real.exp (k * h) - 1) := mul_nonneg hk hφnn
        exact mul_nonneg h3 (abs_nonneg _)
      linarith
  have hφlt : Real.exp (k * h) - 1 < (ε / 2) / P := hδe h ⟨hh0, hhδe⟩
  have hPle : (Real.exp (k * h) - 1) * P ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hφlt.le hPpos.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hPpos)] at h1
  have hPe : (Real.exp (k * h) - 1) * P = k * (Real.exp (k * h) - 1) * |A t| +
      (Real.exp (k * h) - 1) * (J t + ε / 2) := by
    rw [hP]
    ring
  have hE2 : Real.exp (k * h) * (J t + ε / 2) =
      (J t + ε / 2) + (Real.exp (k * h) - 1) * (J t + ε / 2) := by
    ring
  have hmain2 : ((Real.exp (k * h) - 1) / h) * A t +
      Real.exp (k * h) * (J t + ε / 2) ≤ k * A t + J t + ε := by
    linarith [hEcase, hE2.le, hE2.ge, hPle, hPe.le, hPe.ge]
  have hAh : A (t + h) - A t ≤
      h * (((Real.exp (k * h) - 1) / h) * A t + Real.exp (k * h) * (J t + ε / 2)) := by
    have h2 : Real.exp (k * h) * (A t + h * (J t + ε / 2)) =
        (Real.exp (k * h) - 1) * A t + A t +
          h * (Real.exp (k * h) * (J t + ε / 2)) := by
      ring
    rw [h2] at hstep
    have h3 : h * (((Real.exp (k * h) - 1) / h) * A t) = (Real.exp (k * h) - 1) * A t := by
      field_simp
    linarith [hstep, h3.le, h3.ge]
  rw [div_le_iff₀ hh0]
  exact (hAh.trans (mul_le_mul_of_nonneg_left hmain2 hh0.le)).trans
    (le_of_eq (mul_comm h (k * A t + J t + ε)))

end DifferentialGeometry.Analysis
