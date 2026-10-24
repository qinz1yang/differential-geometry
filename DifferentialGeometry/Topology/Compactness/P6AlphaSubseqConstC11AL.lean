import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import DifferentialGeometry.Topology.Compactness.SubsequenceUniformBound

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_const_eventually_of_subseq (P : ℝ → ℕ → Prop)
    (hmono : ∀ (C C' : ℝ) (n : ℕ), C ≤ C' → P C n → P C' n)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C : ℝ, ∀ᶠ k in atTop, P C (φ (ψ k))) :
    ∃ C : ℝ, ∀ᶠ n in atTop, P C n :=
  DifferentialGeometry.Topology.exists_const_eventually_of_subseq P hmono hsub

theorem exists_const_ge_one_eventually_of_subseq (P : ℝ → ℕ → Prop)
    (hmono : ∀ (C C' : ℝ) (n : ℕ), C ≤ C' → P C n → P C' n)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C : ℝ, ∀ᶠ k in atTop, P C (φ (ψ k))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, P C n := by
  obtain ⟨C, hC⟩ :=
    DifferentialGeometry.Topology.exists_const_eventually_of_subseq P hmono hsub
  exact ⟨max C 1, le_max_right _ _, hC.mono fun n h => hmono C _ n (le_max_left _ _) h⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
