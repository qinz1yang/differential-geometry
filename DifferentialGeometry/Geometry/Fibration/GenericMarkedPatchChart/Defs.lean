module

public import Mathlib.Analysis.Normed.Module.Basic

public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Function

namespace DifferentialGeometry.Geometry.Collapse

section Patch

@[expose] def markedPatch {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : Set H) (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ) : Set H :=
  {w | w ∈ Z ∧ 9 / 10 * R < v w ∧ ‖u w‖ < 11 / 2 * ℓ * R}

@[expose] def markedCondition {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ) : Set H :=
  {w | 9 / 10 * R < v w ∧ ‖u w‖ < 11 / 2 * ℓ * R}

end Patch

end DifferentialGeometry.Geometry.Collapse
