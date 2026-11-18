module

public import Mathlib.Analysis.Quaternion

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem mem_unitary_of_normSq {a : Quaternion ℝ} (h : Quaternion.normSq a = 1) :
    a ∈ unitary (Quaternion ℝ) :=
  Unitary.mem_iff.mpr ⟨by rw [Quaternion.star_mul_self, h]; rfl,
    by rw [Quaternion.self_mul_star, h]; rfl⟩

end DifferentialGeometry.Analysis
