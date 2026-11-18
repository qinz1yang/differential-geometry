module

public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem dite_mem_of_both {P : Prop} [Decidable P] {f : P → ℝ} {c : ℝ} (R : ℝ → Prop)
    (hf : ∀ h, R (f h)) (hc : R c) : R (if h : P then f h else c) := by
  by_cases h : P
  · rw [dite_eq_left h]
    exact hf h
  · rw [dite_eq_right h]
    exact hc

end DifferentialGeometry.Analysis
