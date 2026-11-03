module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_uniform_threshold_of_seq_eventually
    {P : ℕ → ℝ → Prop}
    (h : ∀ (ν : ℕ → ℕ) (t : ℕ → ℝ), Tendsto t atTop atTop →
      ∀ᶠ k in atTop, P (ν k) (t k)) :
    ∃ T : ℝ, 0 < T ∧ ∀ n t, T ≤ t → P n t := by
  by_contra hcon
  have hbad : ∀ k : ℕ, ∃ (n : ℕ) (t : ℝ), (k : ℝ) + 1 ≤ t ∧ ¬ P n t := by
    intro k
    by_contra hk
    apply hcon
    refine ⟨(k : ℝ) + 1, by positivity, fun n t ht => ?_⟩
    by_contra hP
    exact hk ⟨n, t, ht, hP⟩
  choose ν t ht hP using hbad
  have htend : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith [ht k]) tendsto_natCast_atTop_atTop
  obtain ⟨k, hk⟩ := (h ν t htend).exists
  exact hP k hk

end DifferentialGeometry.Analysis.Calculus
