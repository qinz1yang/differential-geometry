/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Density.HausdorffComparison

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure

theorem ae_dimensionalUpperDensity_eq_zero_of_notMem
    {X : Type*} [MetricSpace X] (μ : OuterMeasure X) (hμ : OuterMeasure.IsBorelRegular μ)
    (n : ℝ) (hn : 0 ≤ n) (A : Set X) (hA : μ.IsCaratheodory A) (hAfin : μ A < ∞) :
    ∀ᵐ x ∂hausdorffOuterMeasure (X := X) n hn, x ∉ A →
      dimensionalUpperDensity μ n hn A x = 0 := by
  rw [ae_iff]
  simpa only [not_imp] using
    hausdorffOuterMeasure_upperDensity_eq_zero_outside μ hμ hn hA hAfin

end DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure
