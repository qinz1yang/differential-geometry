module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

public section

open Set

namespace DifferentialGeometry.Topology.Continuous

theorem exists_pos_le_of_continuousOn_pos {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x) :
    ∃ η > 0, ∀ x ∈ Icc (0 : ℝ) 1, η ≤ f x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hf
  refine ⟨f x₀ / 2, half_pos (hpos x₀ hx₀), fun x hx => ?_⟩
  exact (by linarith [hpos x₀ hx₀] : f x₀ / 2 ≤ f x₀).trans (hmin hx)

end DifferentialGeometry.Topology.Continuous
