module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_subsolution_of_zero_initial_not_vanishing :
    ∃ ρ : ℝ → ℝ → ℝ, ρ 0 0 = 0 ∧
      (∀ x t, deriv (fun s : ℝ => ρ x s) t ≤ deriv (deriv (fun y : ℝ => ρ y t)) x) ∧
      ∃ x t, ρ x t ≠ 0 :=
  ⟨fun _ t => -t, by norm_num, fun x t => by simp, 1, 1, by norm_num⟩

end DifferentialGeometry.Analysis
