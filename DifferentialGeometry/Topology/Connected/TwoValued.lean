module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem eq_const_or_eq_const_of_two_valued {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {g : X → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b) (h : ∀ x, g x = a ∨ g x = b) :
    (∀ x, g x = a) ∨ ∀ x, g x = b := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hne
  have h₁ : g x₁ = b := (h x₁).resolve_left hx₁
  have h₂ : g x₂ = a := (h x₂).resolve_right hx₂
  have hm : (a + b) / 2 ∈ range g :=
    (isPreconnected_range hg).Icc_subset ⟨x₂, h₂⟩ ⟨x₁, h₁⟩ ⟨by linarith, by linarith⟩
  obtain ⟨x, hx⟩ := hm
  rcases h x with h' | h' <;> rw [h'] at hx <;> linarith

end DifferentialGeometry.Topology
