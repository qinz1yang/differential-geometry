module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Choose

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_threshold_of_sequence {P : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ β : ℕ → ℝ, (∀ n, 0 < β n) → Tendsto β atTop (𝓝 0) → (∀ n, β n < c) →
      (∀ n, ¬ P (β n)) → False) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ → P b := by
  by_contra hcon
  push Not at hcon
  have hn : ∀ n : ℕ, ∃ b, 0 < b ∧ b < min (1 / ((n : ℝ) + 1)) c ∧ ¬ P b := fun n =>
    hcon _ (lt_min (by positivity) hc)
  choose β hβ0 hβlt hβP using hn
  refine h β hβ0 ?_ (fun n => (hβlt n).trans_le (min_le_right _ _)) hβP
  exact squeeze_zero' (Eventually.of_forall fun n => (hβ0 n).le)
    (Eventually.of_forall fun n => ((hβlt n).trans_le (min_le_left _ _)).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end DifferentialGeometry.Analysis
