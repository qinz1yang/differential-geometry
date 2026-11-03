module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

open MeasureTheory

namespace ContinuousLinearMap

variable {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem norm_compLpL_of_norm_map (L : X →L[ℝ] Y)
    (hL : ∀ x, ‖L x‖ = ‖x‖) (u : Lp X 2 μ) :
    ‖L.compLpL 2 μ u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable (L.compLpL 2 μ u))
    (Lp.aestronglyMeasurable u)
    ((L.coeFn_compLpL (p := 2) (μ := μ) u).mono fun t ht => by
      rw [ht, hL])

end ContinuousLinearMap
