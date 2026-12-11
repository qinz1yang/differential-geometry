module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.SymmetricCutoff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

def smoothTransitionRamp (a b c : ℝ) : ℝ → ℝ :=
  fun r => c * ∫ t in (0 : ℝ)..r, Real.smoothTransition ((b - t) / (b - a))

theorem hasDerivAt_smoothTransitionRamp {a b c r : ℝ} (hab : a < b) :
    HasDerivAt (smoothTransitionRamp a b c)
      (c * Real.smoothTransition ((b - r) / (b - a))) r := by
  have hcont : Continuous (fun t : ℝ => Real.smoothTransition ((b - t) / (b - a))) :=
    Real.smoothTransition.continuous.comp
      ((continuous_const.sub continuous_id).div continuous_const
        (fun _ => (sub_pos.mpr hab).ne'))
  have h := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 r)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt
  exact h.const_mul c

theorem deriv_smoothTransitionRamp {a b c r : ℝ} (hab : a < b) :
    deriv (smoothTransitionRamp a b c) r =
      c * Real.smoothTransition ((b - r) / (b - a)) :=
  (hasDerivAt_smoothTransitionRamp (c := c) hab).deriv

theorem contDiff_smoothTransitionRamp {a b c : ℝ} (hab : a < b) :
    ContDiff ℝ ∞ (smoothTransitionRamp a b c) := by
  rw [contDiff_infty_iff_deriv]
  constructor
  · intro r
    exact (hasDerivAt_smoothTransitionRamp (c := c) hab).differentiableAt
  · have hderiv : deriv (smoothTransitionRamp a b c) =
        fun r => c * Real.smoothTransition ((b - r) / (b - a)) :=
      funext fun r => deriv_smoothTransitionRamp (c := c) (r := r) hab
    rw [hderiv]
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const (b - a)))

theorem deriv_smoothTransitionRamp_nonneg {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c) (r : ℝ) :
    0 ≤ deriv (smoothTransitionRamp a b c) r := by
  rw [deriv_smoothTransitionRamp (c := c) hab]
  exact mul_nonneg hc (Real.smoothTransition.nonneg _)

theorem deriv_smoothTransitionRamp_le {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c) (r : ℝ) :
    deriv (smoothTransitionRamp a b c) r ≤ c := by
  rw [deriv_smoothTransitionRamp (c := c) hab]
  calc
    c * Real.smoothTransition ((b - r) / (b - a)) ≤ c * 1 :=
      mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hc
    _ = c := mul_one c

theorem antitone_deriv_smoothTransitionRamp {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c) :
    Antitone (deriv (smoothTransitionRamp a b c)) := by
  intro x y hxy
  rw [deriv_smoothTransitionRamp (c := c) hab, deriv_smoothTransitionRamp (c := c) hab]
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hab).le

theorem deriv_deriv_smoothTransitionRamp_nonpos {a b c : ℝ}
    (hab : a < b) (hc : 0 ≤ c) (r : ℝ) :
    deriv (deriv (smoothTransitionRamp a b c)) r ≤ 0 :=
  (antitone_deriv_smoothTransitionRamp hab hc).deriv_nonpos

theorem smoothTransitionRamp_of_le_left {a b c r : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : r ≤ a) :
    smoothTransitionRamp a b c r = c * r := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint : (∫ t in (0 : ℝ)..r,
      Real.smoothTransition ((b - t) / (b - a))) = r := by
    calc
      _ = ∫ _ in (0 : ℝ)..r, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        apply Real.smoothTransition.one_of_one_le
        rw [le_div_iff₀ hba]
        have htle : t ≤ max 0 r := ht.2
        have hmax : max 0 r ≤ a := max_le ha.le hr
        linarith
      _ = r := by simp
  rw [smoothTransitionRamp, hint]

private theorem integral_smoothTransitionRamp_middle {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, Real.smoothTransition ((b - t) / (b - a))) = (b - a) / 2 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have h1 : (∫ t in a..b, Real.smoothTransition ((b - t) / (b - a))) =
      ∫ y in (0 : ℝ)..(b - a), Real.smoothTransition (y / (b - a)) := by
    simpa only [one_mul, inv_one, one_smul, sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_mul
        (f := fun y : ℝ => Real.smoothTransition (y / (b - a)))
        (a := a) (b := b) (c := 1) (d := b) one_ne_zero)
  have h2 : (∫ y in (0 : ℝ)..(b - a), Real.smoothTransition (y / (b - a))) =
      (b - a) * ∫ y in (0 : ℝ)..1, Real.smoothTransition y := by
    simpa only [zero_div, div_self hba, smul_eq_mul] using
      (intervalIntegral.integral_comp_div
        (f := Real.smoothTransition) (a := (0 : ℝ)) (b := b - a) (c := b - a) hba)
  rw [h1, h2, integral_smoothTransition]
  ring

private theorem integral_smoothTransitionRamp_zero_to_left {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    (∫ t in (0 : ℝ)..a, Real.smoothTransition ((b - t) / (b - a))) = a := by
  have hba : 0 < b - a := sub_pos.mpr hab
  calc
    _ = ∫ _ in (0 : ℝ)..a, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply Real.smoothTransition.one_of_one_le
      rw [le_div_iff₀ hba]
      have htle : t ≤ a := by simpa [max_eq_right ha.le] using ht.2
      linarith
    _ = a := by simp

private theorem integral_smoothTransitionRamp_zero_to_right {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    (∫ t in (0 : ℝ)..b, Real.smoothTransition ((b - t) / (b - a))) = (a + b) / 2 := by
  have hcont : Continuous (fun t : ℝ => Real.smoothTransition ((b - t) / (b - a))) :=
    Real.smoothTransition.continuous.comp
      ((continuous_const.sub continuous_id).div_const (b - a))
  have hleft := integral_smoothTransitionRamp_zero_to_left ha hab
  have hmid := integral_smoothTransitionRamp_middle hab
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 a) (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b)
  rw [hleft, hmid] at hsplit
  linarith

theorem smoothTransitionRamp_of_right_le {a b c r : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : b ≤ r) :
    smoothTransitionRamp a b c r = c * (a + b) / 2 := by
  have hcont : Continuous (fun t : ℝ => Real.smoothTransition ((b - t) / (b - a))) :=
    Real.smoothTransition.continuous.comp
      ((continuous_const.sub continuous_id).div_const (b - a))
  have hzero : (∫ t in b..r, Real.smoothTransition ((b - t) / (b - a))) = 0 := by
    calc
      _ = ∫ _ in b..r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        apply Real.smoothTransition.zero_of_nonpos
        have hmem : t ∈ Icc b r := uIcc_of_le hr ▸ ht
        have hbt : b ≤ t := hmem.1
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 b) (hcont.intervalIntegrable (μ := MeasureTheory.volume) b r)
  have h0r : (∫ t in (0 : ℝ)..r,
      Real.smoothTransition ((b - t) / (b - a))) = (a + b) / 2 := by
    rw [← hsplit, integral_smoothTransitionRamp_zero_to_right ha hab, hzero, add_zero]
  rw [smoothTransitionRamp, h0r]
  ring

theorem exists_smooth_ramp (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    ∃ theta : ℝ → ℝ, ContDiff ℝ ∞ theta ∧
      (∀ r, r ≤ a → theta r = c * r) ∧
      (∀ r, b ≤ r → theta r = c * (a + b) / 2) ∧
      (∀ r, 0 ≤ deriv theta r ∧ deriv theta r ≤ c) ∧
      (∀ r, deriv (deriv theta) r ≤ 0) := by
  refine ⟨smoothTransitionRamp a b c, contDiff_smoothTransitionRamp hab,
    ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact smoothTransitionRamp_of_le_left ha hab hr
  · intro r hr
    exact smoothTransitionRamp_of_right_le ha hab hr
  · intro r
    exact ⟨deriv_smoothTransitionRamp_nonneg hab hc.le r,
      deriv_smoothTransitionRamp_le hab hc.le r⟩
  · intro r
    exact deriv_deriv_smoothTransitionRamp_nonpos hab hc.le r

end DifferentialGeometry.Analysis
