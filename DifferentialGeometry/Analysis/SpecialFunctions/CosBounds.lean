module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem three_le_four_sub_cos_sq (b : ℝ) : 3 ≤ 4 - Real.cos (2 * Real.pi * b) ^ 2 := by
  nlinarith [Real.cos_sq_le_one (2 * Real.pi * b)]

end DifferentialGeometry.Analysis
