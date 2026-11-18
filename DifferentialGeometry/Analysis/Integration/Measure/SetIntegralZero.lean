module

public import DifferentialGeometry.Analysis.Integration.Measure.SetIntegral

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration

theorem setLIntegral_eq_zero_of_forall_mem_eq_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} {f : X → ℝ≥0∞} (hf : ∀ x ∈ s, f x = 0) :
    ∫⁻ x in s, f x ∂μ = 0 := by
  have h := MeasureTheory.setLIntegral_eq_of_subset_of_eq_zero_on_sdiff μ
    (s := ∅) (t := s) (f := f) (empty_subset s) (fun x hx => hf x hx.1)
  simpa using h

end DifferentialGeometry.Analysis.Integration
