module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

open MeasureTheory

namespace ContinuousLinearMap

variable {α X Y : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem compLpL_const (L : X →L[ℝ] Y) (x : X) :
    L.compLpL 2 μ (Lp.const 2 μ x) = Lp.const 2 μ (L x) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (p := 2) (μ := μ) (Lp.const 2 μ x),
    Lp.coeFn_const (μ := μ) (p := 2) (c := x),
    Lp.coeFn_const (μ := μ) (p := 2) (c := L x)] with t ht1 ht2 ht3
  rw [ht1, ht2, ht3]
  rfl

end ContinuousLinearMap
