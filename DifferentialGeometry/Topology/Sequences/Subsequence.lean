module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Topology.Sequences

theorem exists_strict_mono_lt_or_bdd (u b : ℕ → ℝ) (_hb : Tendsto b atTop atTop) :
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, b n < u (ψ n)) ∨
      ∃ M : ℝ, ∀ᶠ k in atTop, u k ≤ M := by
  by_cases h : ∀ M : ℝ, ∃ᶠ k in atTop, M < u k
  · exact Or.inl (extraction_forall_of_frequently fun n => h (b n))
  · simp only [not_forall, not_frequently, not_lt] at h
    exact Or.inr h

end DifferentialGeometry.Topology.Sequences
