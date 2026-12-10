module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure

theorem setLIntegral_le_mul_measure_of_forall_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} {f : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : ∀ x ∈ s, f x ≤ c) :
    ∫⁻ x in s, f x ∂μ ≤ c * μ s := by
  calc
    ∫⁻ x in s, f x ∂μ ≤ ∫⁻ _x in s, c ∂μ :=
      setLIntegral_mono measurable_const hf
    _ = c * μ s := setLIntegral_const s c

theorem mul_measure_le_setLIntegral_of_forall_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} {f : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, c ≤ f x) :
    c * μ s ≤ ∫⁻ x in s, f x ∂μ := by
  calc
    c * μ s = ∫⁻ _x in s, c ∂μ := (setLIntegral_const s c).symm
    _ ≤ ∫⁻ x in s, f x ∂μ := setLIntegral_mono' hs hf

end DifferentialGeometry.Analysis.Integration.Measure
