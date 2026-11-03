module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

theorem weighted_le_of_window_comparison_of_nonpos {A Err S : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t)
    (hS : ContinuousOn S (uIcc s t)) (hErr : ContinuousOn Err (Icc s t))
    (hwindow : Real.exp (∫ v in s..t, S v / 2) * A t ≤
      A s + ∫ v in s..t, Real.exp (∫ w in s..v, S w / 2) * (-2 * Real.pi + Err v))
    (hforce : ∀ v ∈ Icc s t, -2 * Real.pi + Err v ≤ 0) :
    Real.exp (∫ v in s..t, S v / 2) * A t ≤ A s := by
  have hpr : ContinuousOn (fun v => ∫ w in s..v, S w / 2) (Icc s t) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (f := fun w => S w / 2) (hS.div_const 2).intervalIntegrable
      (left_mem_uIcc (a := s) (b := t))
    simpa only [uIcc_of_le hst] using h
  have hφ : ContinuousOn (fun v => Real.exp (∫ w in s..v, S w / 2)) (Icc s t) :=
    Real.continuous_exp.comp_continuousOn hpr
  have hprod : ContinuousOn
      (fun v => Real.exp (∫ w in s..v, S w / 2) * (-2 * Real.pi + Err v)) (Icc s t) :=
    hφ.mul (continuousOn_const.add hErr)
  have hnonpos : (∫ v in s..t,
      Real.exp (∫ w in s..v, S w / 2) * (-2 * Real.pi + Err v)) ≤ 0 := by
    calc (∫ v in s..t,
        Real.exp (∫ w in s..v, S w / 2) * (-2 * Real.pi + Err v))
        ≤ ∫ v in s..t, (0 : ℝ) :=
          intervalIntegral.integral_mono_on hst (hprod.intervalIntegrable_of_Icc hst)
            intervalIntegrable_const
            (fun v hv => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hforce v hv))
      _ = 0 := by simp
  linarith

theorem le_of_window_comparison_of_nonpos_of_nonneg {A Err S : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hA : 0 ≤ A t)
    (hS : ContinuousOn S (uIcc s t)) (hErr : ContinuousOn Err (Icc s t))
    (hwindow : Real.exp (∫ v in s..t, S v / 2) * A t ≤
      A s + ∫ v in s..t, Real.exp (∫ w in s..v, S w / 2) * (-2 * Real.pi + Err v))
    (hforce : ∀ v ∈ Icc s t, -2 * Real.pi + Err v ≤ 0)
    (hSnn : ∀ v ∈ Icc s t, 0 ≤ S v) :
    A t ≤ A s := by
  have hweighted := weighted_le_of_window_comparison_of_nonpos hst hS hErr hwindow hforce
  have hint : 0 ≤ ∫ v in s..t, S v / 2 :=
    intervalIntegral.integral_nonneg hst fun v hv => div_nonneg (hSnn v hv) (by norm_num)
  have hE : 1 ≤ Real.exp (∫ v in s..t, S v / 2) := Real.one_le_exp hint
  have h1 : A t ≤ Real.exp (∫ v in s..t, S v / 2) * A t := by
    calc A t = 1 * A t := (one_mul _).symm
      _ ≤ Real.exp (∫ v in s..t, S v / 2) * A t :=
        mul_le_mul_of_nonneg_right hE hA
  exact h1.trans hweighted

end DifferentialGeometry.Analysis
