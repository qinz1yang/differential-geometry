module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Geometry.Collapse

theorem eq_zero_of_integral_eq_zero_of_continuous_nonneg {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    {f : X → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hint : Integrable f μ)
    (h0 : ∫ x, f x ∂μ = 0) : f = 0 :=
  (hf.ae_eq_iff_eq μ continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg (fun x => hnn x) hint).mp h0)

end DifferentialGeometry.Geometry.Collapse
