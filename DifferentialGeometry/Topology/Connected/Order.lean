module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace IsPreconnected

theorem pos_of_ne_zero {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f : X → ℝ} (hf : ContinuousOn f s) (hne : ∀ x ∈ s, f x ≠ 0) {x₀ : X} (hx₀ : x₀ ∈ s)
    (hpos : 0 < f x₀) : ∀ x ∈ s, 0 < f x := by
  intro x hx
  by_contra h
  have h0 : (0 : ℝ) ∈ Set.Icc (f x) (f x₀) := ⟨le_of_not_gt h, hpos.le⟩
  obtain ⟨y, hy, hy0⟩ := hs.intermediate_value hx hx₀ hf h0
  exact hne y hy hy0

end IsPreconnected
