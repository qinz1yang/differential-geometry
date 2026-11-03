module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Lp

theorem eq_of_injective_apply_ae_eq
    {Ω X Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ≥0∞} {μ : Measure Ω} (D : X →L[ℝ] Y) (hD : Function.Injective D)
    (u v : Lp X p μ) (h : ∀ᵐ t ∂μ, D (u t) = D (v t)) : u = v := by
  apply Lp.ext
  filter_upwards [h] with t ht
  exact hD ht

end MeasureTheory.Lp

end
