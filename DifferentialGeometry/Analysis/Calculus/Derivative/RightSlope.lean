module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem exists_right_slope_bound_data (k : ℝ) (hk : 0 ≤ k) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc (0 : ℝ) 1) ∧
      ∀ v ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ 1 →
        (F (v + h) - F v) / h ≤ k * F v + ε := by
  refine ⟨fun _ => 1, continuousOn_const,
    fun v hv ε hε => ⟨1, one_pos, fun h hh hb => ?_⟩⟩
  rw [sub_self, zero_div]
  linarith [hk, hε]

end DifferentialGeometry.Analysis
