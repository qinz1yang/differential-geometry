module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Analysis

theorem norm_add_sq_lt_of_one_add_inner_lt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {v w : V} {c : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : 1 + inner ℝ v w < c) : ‖v + w‖ ^ 2 < 2 * c := by
  rw [norm_add_sq_real, hv, hw]
  linarith

theorem norm_sub_lt_of_one_add_inner_lt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {v v' w : V} {c : ℝ} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    (hw : ‖w‖ = 1) (h : 1 + inner ℝ v w < c) (h' : 1 + inner ℝ v' w < c) :
    ‖v - v'‖ < 2 * Real.sqrt (2 * c) := by
  have h₁ : ‖v + w‖ < Real.sqrt (2 * c) :=
    Real.lt_sqrt_of_sq_lt (norm_add_sq_lt_of_one_add_inner_lt hv hw h)
  have h₂ : ‖v' + w‖ < Real.sqrt (2 * c) :=
    Real.lt_sqrt_of_sq_lt (norm_add_sq_lt_of_one_add_inner_lt hv' hw h')
  have hsub : v - v' = (v + w) - (v' + w) := by abel
  rw [hsub]
  linarith [norm_sub_le (v + w) (v' + w)]

end DifferentialGeometry.Analysis
