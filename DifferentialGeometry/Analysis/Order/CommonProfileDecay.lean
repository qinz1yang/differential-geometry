module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Analysis.Order.CommonProfile

@[expose] public section

open DifferentialGeometry.Analysis.Order

set_option autoImplicit false

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Order

theorem commonProfile_tendsto_zero {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, b n < ε) :
    Tendsto (commonProfile b) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun t => ha.trans (commonProfile_pos hb t)
  · intro ε hε
    obtain ⟨n, hn⟩ := hsmall ε hε
    filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
    exact ((commonProfile_interval_budgets hb n t ht).1).trans hn

theorem exists_decaying_commonProfile {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) :
    ∃ δ : ℝ → ℝ, (∀ t, 0 < δ t) ∧ Antitone δ ∧ (∀ t, δ t < 1) ∧
      Tendsto δ atTop (𝓝 0) ∧
      ∀ (n : ℕ) (t : ℝ), (n : ℝ) ≤ t → δ t < b n ∧ δ t < b (n + 1) := by
  simpa using
    (exists_antitone_tendsto_zero_lt_budgets 0
      (b := fun _ : Fin 1 => b) (fun _ n => hb n))

end DifferentialGeometry.Analysis.Order
