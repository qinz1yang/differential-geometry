module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

noncomputable section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Integration.Integral

theorem two_mul_abs_intervalIntegral_le_of_pointwise_bound {f : ℝ → ℝ} {C : ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * |f s| ≤ C) :
    2 * |∫ s in (0 : ℝ)..1, f s| ≤ C := by
  have h2 : IntervalIntegrable (fun s : ℝ => 2 * |f s|) volume 0 1 :=
    hf.abs.const_mul 2
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := f) (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hmono : (∫ s in (0 : ℝ)..1, 2 * |f s|) ≤ ∫ _s in (0 : ℝ)..1, C :=
    intervalIntegral.integral_mono_on (by norm_num) h2 intervalIntegrable_const h
  calc
    2 * |∫ s in (0 : ℝ)..1, f s| ≤ 2 * (∫ s in (0 : ℝ)..1, |f s|) :=
      mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = ∫ s in (0 : ℝ)..1, 2 * |f s| := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ _s in (0 : ℝ)..1, C := hmono
    _ = C := by
      rw [intervalIntegral.integral_const]
      norm_num

end DifferentialGeometry.Analysis.Integration.Integral

end
