module

public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Analysis.Calculus.SlopeLimits

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem not_exists_tendsto_div_of_eventually_eq_zero_of_neg_bound {A : ℝ → ℝ} {th : ℝ}
    (hth : th < 0) (hA : ∀ᶠ h in 𝓝[>] (0 : ℝ), A h = 0) :
    ¬ ∃ c : ℝ, c ≤ th ∧ Tendsto (fun h : ℝ => A h / h) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  rintro ⟨c, hc, ht⟩
  have hc0 : c = 0 := tendsto_div_eq_zero_of_eventually_eq_zero hA ht
  linarith

end DifferentialGeometry.Analysis
