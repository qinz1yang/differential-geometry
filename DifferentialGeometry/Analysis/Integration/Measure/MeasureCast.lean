module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Integration.Measure

open MeasureTheory

theorem measure_cast_apply {X : Type*}
    {m₁ m₂ : MeasurableSpace X} (hm : m₁ = m₂)
    (μ : @Measure X m₁) (A : Set X) :
    (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) A = μ A := by
  cases hm
  rfl

end DifferentialGeometry.Analysis.Integration.Measure
