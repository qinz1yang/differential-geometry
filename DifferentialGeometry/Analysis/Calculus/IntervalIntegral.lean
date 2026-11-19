module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.LeftRight

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem integral_interval_comp_sub_left_rpow {a t : ℝ} (ha : -1 < a) :
    ∫ s : ℝ in t / 2..t, (t - s) ^ a = (t / 2) ^ (a + 1) / (a + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ a) t]
  simp only [sub_self]
  rw [show t - t / 2 = t / 2 by ring]
  rw [integral_rpow (Or.inl ha)]
  have hexp : 0 < a + 1 := by linarith
  rw [Real.zero_rpow hexp.ne']
  ring

theorem integral_Ioc_comp_sub_left_rpow {a t : ℝ} (ha : -1 < a) (ht : 0 ≤ t) :
    ∫ s in Set.Ioc (t / 2) t, (t - s) ^ a = (t / 2) ^ (a + 1) / (a + 1) := by
  rw [← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t)]
  exact integral_interval_comp_sub_left_rpow ha

theorem integral_rpow_neg_three_quarters :
    (∫ s in (0 : ℝ)..1, s ^ (-(3 / 4) : ℝ)) = 4 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
  norm_num

theorem integral_rpow_neg_one_quarter :
    (∫ s in (0 : ℝ)..1, s ^ (-(1 / 4) : ℝ)) = 4 / 3 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4)))]
  norm_num

theorem integral_rpow_one_quarter :
    (∫ s in (0 : ℝ)..1, s ^ ((1 / 4) : ℝ)) = 4 / 5 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 / 4)))]
  norm_num

theorem hasDerivAt_le_of_eventually_le_add_intervalIntegral
    {f L : ℝ → ℝ} {b d : ℝ} (hf : HasDerivAt f d b)
    (hL : Continuous L)
    (hbound : ∀ᶠ a in 𝓝[<] b, f b ≤ f a + ∫ s in a..b, L s) :
    d ≤ L b := by
  have hI : HasDerivAt (fun a ↦ ∫ s in a..b, L s) (-L b) b :=
    intervalIntegral.integral_hasDerivAt_left
      (by simp) hL.stronglyMeasurable.stronglyMeasurableAtFilter hL.continuousAt
  have hG := hf.add hI
  have hlim := hG.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  have hnonpos : d + -L b ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [hbound, self_mem_nhdsWithin] with a ha hab
    rw [slope_def_field]
    apply div_nonpos_of_nonneg_of_nonpos
    · simpa only [Pi.add_apply, intervalIntegral.integral_same, add_zero, sub_nonneg] using ha
    · exact sub_nonpos.mpr hab.le
  linarith

end DifferentialGeometry.Analysis.Calculus
