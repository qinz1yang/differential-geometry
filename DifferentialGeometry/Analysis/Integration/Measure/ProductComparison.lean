module

public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

theorem lintegral_prod_le_mul_lintegral_prod {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ≥0∞}
    (hν : ν ≤ C • μ) {f : ℝ × α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂((volume : Measure ℝ).prod ν) ≤
      C * ∫⁻ z, f z ∂((volume : Measure ℝ).prod μ) := by
  let g : ℝ → α → ℝ≥0∞ := fun t x => f (t, x)
  have hg : Measurable (Function.uncurry g) := by
    change Measurable f
    exact hf
  have hinner_meas : Measurable fun t => ∫⁻ x, g t x ∂μ :=
    hg.lintegral_prod_right
  calc
    ∫⁻ z, f z ∂((volume : Measure ℝ).prod ν) =
        ∫⁻ t, ∫⁻ x, f (t, x) ∂ν ∂volume :=
      lintegral_prod f hf.aemeasurable
    _ ≤ ∫⁻ t, C * (∫⁻ x, f (t, x) ∂μ) ∂volume := by
      refine lintegral_mono fun t => ?_
      calc
        ∫⁻ x, f (t, x) ∂ν ≤ ∫⁻ x, f (t, x) ∂(C • μ) :=
          lintegral_mono' hν (le_refl _)
        _ = C * ∫⁻ x, f (t, x) ∂μ := by
          rw [lintegral_smul_measure]
          rfl
    _ = C * ∫⁻ t, ∫⁻ x, f (t, x) ∂μ ∂volume := by
      simpa only [g] using lintegral_const_mul C hinner_meas
    _ = C * ∫⁻ z, f z ∂((volume : Measure ℝ).prod μ) := by
      rw [lintegral_prod f hf.aemeasurable]

theorem integral_le_mul_integral_of_measure_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ≥0∞}
    (hν : ν ≤ C • μ) {f : α → ℝ} (hf : Integrable f (C • μ))
    (hf_nonneg : 0 ≤ᵐ[C • μ] f) :
    ∫ x, f x ∂ν ≤ C.toReal * ∫ x, f x ∂μ := by
  have h := integral_mono_measure hν hf_nonneg hf
  rwa [integral_smul_measure, smul_eq_mul] at h

end MeasureTheory
