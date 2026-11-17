module

public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem mul_mem_unit {c : ℝ} (hc : 0 ≤ c ∧ c < 1) (τ : unitInterval) :
    0 ≤ (1 - (τ : ℝ)) * c ∧ (1 - (τ : ℝ)) * c < 1 := by
  have h0 := τ.2.1
  have h1 := τ.2.2
  constructor <;> nlinarith [hc.1, hc.2]

end DifferentialGeometry.Analysis
