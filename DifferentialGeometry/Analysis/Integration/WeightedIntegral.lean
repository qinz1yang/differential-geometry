module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

theorem intervalIntegral_sqrt_le_two_mul_sqrt_mul_sSup {v : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hbdd : BddAbove ((fun s => Real.sqrt ((s - a) * v s)) '' Set.Icc a b))
    (hint : IntervalIntegrable (fun s => Real.sqrt (v s)) volume a b) :
    (∫ s in a..b, Real.sqrt (v s)) ≤
      2 * Real.sqrt (b - a) * sSup ((fun s => Real.sqrt ((s - a) * v s)) '' Set.Icc a b) := by
  let Ms : ℝ := sSup ((fun s => Real.sqrt ((s - a) * v s)) '' Set.Icc a b)
  have hmem : ∀ s ∈ Set.Ioo a b, Real.sqrt ((s - a) * v s) ≤ Ms := by
    intro s hs
    exact le_csSup hbdd ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  have hpt : ∀ s ∈ Set.Ioo a b, Real.sqrt (v s) ≤ Ms * (s - a) ^ (-(1 / 2) : ℝ) := by
    intro s hs
    have hsa : 0 < s - a := sub_pos.mpr hs.1
    have hle := hmem s hs
    by_cases hv : 0 ≤ v s
    · have hsq : Real.sqrt ((s - a) * v s) = Real.sqrt (s - a) * Real.sqrt (v s) :=
        Real.sqrt_mul hsa.le (v s)
      have hle' : Real.sqrt (s - a) * Real.sqrt (v s) ≤ Ms := by
        rwa [hsq] at hle
      have hspos : 0 < Real.sqrt (s - a) := Real.sqrt_pos.mpr hsa
      rw [Real.rpow_neg hsa.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ hspos]
      calc
        Real.sqrt (v s) * Real.sqrt (s - a) = Real.sqrt (s - a) * Real.sqrt (v s) := by ring
        _ ≤ Ms := hle'
    · have hvneg : v s < 0 := lt_of_not_ge hv
      have hsqrtv : Real.sqrt (v s) = 0 := Real.sqrt_eq_zero'.2 hvneg.le
      have hMs : 0 ≤ Ms := (Real.sqrt_nonneg ((s - a) * v s)).trans hle
      rw [hsqrtv, Real.rpow_neg hsa.le, ← Real.sqrt_eq_rpow]
      exact mul_nonneg hMs (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hintg : IntervalIntegrable (fun s : ℝ => Ms * (s - a) ^ (-(1 / 2) : ℝ)) volume a b := by
    have hbase : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) volume 0 (b - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hshift : IntervalIntegrable (fun s : ℝ => (s - a) ^ (-(1 / 2) : ℝ))
        volume (0 + a) ((b - a) + a) :=
      hbase.comp_sub_right a
    simpa using hshift.const_mul Ms
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab.le hint hintg hpt
  have hshiftint : (∫ s in a..b, (s - a) ^ (-(1 / 2) : ℝ)) =
      ∫ u in (0 : ℝ)..(b - a), u ^ (-(1 / 2) : ℝ) := by
    simpa using intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => u ^ (-(1 / 2) : ℝ)) (a := a) (b := b) (d := a)
  have hexp : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
  have hI0 : (∫ u in (0 : ℝ)..(b - a), u ^ (-(1 / 2) : ℝ)) =
      2 * Real.sqrt (b - a) := by
    rw [integral_rpow (a := (0 : ℝ)) (b := b - a) (r := -(1 / 2 : ℝ))
      (Or.inl (by norm_num)), hexp,
      Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), ← Real.sqrt_eq_rpow]
    ring
  have hval : (∫ s in a..b, Ms * (s - a) ^ (-(1 / 2) : ℝ)) =
      2 * Real.sqrt (b - a) * Ms := by
    rw [intervalIntegral.integral_const_mul, hshiftint, hI0]
    ring
  rw [hval] at hmono
  exact hmono

end DifferentialGeometry.Analysis
