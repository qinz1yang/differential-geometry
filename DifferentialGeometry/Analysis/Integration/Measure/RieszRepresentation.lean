/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Integration.Measure.Radon.CaratheodoryIntegral
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

@[expose] public section

open MeasureTheory
open scoped CompactlySupported NNReal

namespace DifferentialGeometry.Analysis.Measure

theorem riesz_representation_nnreal
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (Λ : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0) :
    ∃ μ : OuterMeasure X, IsRadonOuterMeasure μ ∧
      ∀ f : C_c(X, ℝ≥0), (Λ f : ℝ) =
        ∫ x, (f x : ℝ) ∂(@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  refine ⟨(NNRealRMK.rieszMeasure Λ).toOuterMeasure,
    isRadonOuterMeasure_toOuterMeasure _, fun f => ?_⟩
  have hf : StronglyMeasurable (fun x => (f x : ℝ)) :=
    (NNReal.continuous_coe.comp f.continuous).stronglyMeasurable
  change (Λ f : ℝ) =
    ∫ x, (f x : ℝ) ∂(isRadonOuterMeasure_toOuterMeasure
      (NNRealRMK.rieszMeasure Λ)).toCaratheodoryMeasure
  rw [integral_radonCaratheodoryMeasure _ hf, NNRealRMK.integral_rieszMeasure]

end DifferentialGeometry.Analysis.Measure
