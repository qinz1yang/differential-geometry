module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open scoped InnerProductSpace RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_le_norm_sub_smul_of_inner_eq_zero_and_norm_eq_one
    (W T ν : V) (a : ℝ) (hνT : ⟪ν, T⟫_ℝ = 0) (hν : ‖ν‖ = 1) :
    ⟪W, ν⟫_ℝ ≤ ‖W - a • T‖ := by
  have hsub : ⟪W - a • T, ν⟫_ℝ = ⟪W, ν⟫_ℝ := by
    rw [inner_sub_left, inner_smul_left, real_inner_comm ν T, hνT, mul_zero, sub_zero]
  calc
    ⟪W, ν⟫_ℝ = ⟪W - a • T, ν⟫_ℝ := hsub.symm
    _ ≤ ‖W - a • T‖ * ‖ν‖ := real_inner_le_norm _ _
    _ = ‖W - a • T‖ := by rw [hν, mul_one]

end DifferentialGeometry.Analysis
