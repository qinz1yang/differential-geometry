module

public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section


open Set Metric

namespace DifferentialGeometry.Topology

theorem injOn_of_local_injOn {H α : Type*} [PseudoMetricSpace H] (V Z : Set H) (hVZ : V ⊆ Z)
    (κ : H → α)
    (hloc : ∀ w ∈ V, ∃ x : H, ∃ ρ : ℝ, InjOn κ (Z ∩ ball x ρ) ∧
      ∀ w' ∈ V, κ w' = κ w → w' ∈ ball x ρ) :
    InjOn κ V := by
  intro w₁ h₁ w₂ h₂ heq
  obtain ⟨x, ρ, hinj, hball⟩ := hloc w₁ h₁
  exact hinj ⟨hVZ h₁, hball w₁ h₁ rfl⟩ ⟨hVZ h₂, hball w₂ h₂ heq.symm⟩ heq

end DifferentialGeometry.Topology
