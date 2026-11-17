module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem not_exists_pos_le_zero : ¬ (∃ r : ℝ, 0 < r ∧ r ≤ (0 : ℝ)) := by
  exact fun ⟨r, hr, hr0⟩ => absurd hr0 (not_le.mpr hr)

end DifferentialGeometry.Analysis
