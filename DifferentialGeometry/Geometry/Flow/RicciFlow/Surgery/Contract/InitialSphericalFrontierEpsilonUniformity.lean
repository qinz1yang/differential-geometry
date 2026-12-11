module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.InitialSphericalFrontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def HasUniformEpsilonSphericalFrontier (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
      Nonempty (TerminalCorePresentation.{u} D ε Λ)

theorem hasInitialSphericalFrontier_of_uniformEpsilon {τ : ℝ}
    (U : HasUniformEpsilonSphericalFrontier.{u} τ) :
    HasInitialSphericalFrontier.{u} τ := by
  obtain ⟨Λ, hΛ, h⟩ := U (1 / 2) (by norm_num) (by norm_num)
  exact ⟨1 / 2, Λ, by norm_num, by norm_num, hΛ, h⟩

theorem hasUniformEpsilonSphericalFrontier_of_no_terminal_event {τ : ℝ}
    (h : ∀ D : OneStepIncoming.{u}, ¬ τ ≤ D.endTime) :
    HasUniformEpsilonSphericalFrontier.{u} τ := by
  intro ε _ _
  exact ⟨1, le_refl 1, fun D hD => absurd hD (h D)⟩

theorem hasInitialSphericalFrontier_epsilon_step {τ ε ε' Λ : ℝ} (hε : ε ≤ ε')
    (h : ∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
      Nonempty (TerminalCorePresentation.{u} D ε Λ)) :
    ∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
      Nonempty (TerminalCorePresentation.{u} D ε' Λ) :=
  fun D hD => (h D hD).map (fun P => P.monoEpsilon hε)

theorem nonempty_globalStepInputs_of_uniformEpsilon {p : Surgery.Topology.CutoffParameters} {τ ε d : ℝ}
    {k : ℕ} {DiscardedCutOpen : Type u → Prop} (hτ : 0 < τ) (hε : 0 < ε)
    (hε1 : ε < 1) (U : HasUniformEpsilonSphericalFrontier.{u} τ)
    (hneck : ∀ Λ : ℝ, 1 ≤ Λ →
      (∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
        Nonempty (TerminalCorePresentation.{u} D ε Λ)) →
      historicalNeckRecognition.{u} τ ε d k Λ)
    (hcylinder : ∀ Λ : ℝ, 1 ≤ Λ →
      (∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
        Nonempty (TerminalCorePresentation.{u} D ε Λ)) →
      hornCylinderLimit.{u} ε Λ)
    (hprotect : ∀ Λ : ℝ, 1 ≤ Λ →
      (∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
        Nonempty (TerminalCorePresentation.{u} D ε Λ)) →
      protectionInput.{u} τ ε Λ)
    (hpiece : ∀ (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount),
      Surgery.Topology.GeometricCutoffRecord H i p → DiscardedCutOpen (H.event i).discarded.Carrier →
      (H.event i).discarded.toClosedOrientedManifold.componentwiseConnectedSumStandardFactor) :
    Nonempty (GlobalStepInputs.{u} p τ ε d k DiscardedCutOpen) := by
  obtain ⟨Λ, hΛ, hΛpres⟩ := U ε hε hε1
  exact Nonempty.intro
    { endInput :=
        { tau_pos := hτ,
          epsilon_pos := hε,
          epsilon_lt_one := hε1,
          lambda := Λ,
          one_le_lambda := hΛ,
          presentation := hΛpres },
      neckInput := hneck Λ hΛ hΛpres,
      pieceInput := hpiece,
      cylinderInput := hcylinder Λ hΛ hΛpres,
      protectInput := hprotect Λ hΛ hΛpres }

theorem exists_pair_and_globalStepInputs_of_hasInitialSphericalFrontier
    {p : Surgery.Topology.CutoffParameters} {τ d : ℝ} {k : ℕ} {DiscardedCutOpen : Type u → Prop}
    (hτ : 0 < τ) (H : HasInitialSphericalFrontier.{u} τ)
    (hneck : ∀ (ε Λ : ℝ), 0 < ε → ε < 1 → 1 ≤ Λ →
      (∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
        Nonempty (TerminalCorePresentation.{u} D ε Λ)) →
      historicalNeckRecognition.{u} τ ε d k Λ)
    (hcylinder : ∀ (ε Λ : ℝ), 0 < ε → ε < 1 → 1 ≤ Λ →
      (∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
        Nonempty (TerminalCorePresentation.{u} D ε Λ)) →
      hornCylinderLimit.{u} ε Λ)
    (hprotect : ∀ (ε Λ : ℝ), 0 < ε → ε < 1 → 1 ≤ Λ →
      (∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
        Nonempty (TerminalCorePresentation.{u} D ε Λ)) →
      protectionInput.{u} τ ε Λ)
    (hpiece : ∀ (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount),
      Surgery.Topology.GeometricCutoffRecord H i p → DiscardedCutOpen (H.event i).discarded.Carrier →
      (H.event i).discarded.toClosedOrientedManifold.componentwiseConnectedSumStandardFactor) :
    ∃ ε Λ : ℝ, 0 < ε ∧ ε < 1 ∧ 1 ≤ Λ ∧
      Nonempty (GlobalStepInputs.{u} p τ ε d k DiscardedCutOpen) := by
  obtain ⟨ε, Λ, hε, hε1, hΛ, hΛpres⟩ := H
  exact ⟨ε, Λ, hε, hε1, hΛ,
    Nonempty.intro
      { endInput :=
          { tau_pos := hτ,
            epsilon_pos := hε,
            epsilon_lt_one := hε1,
            lambda := Λ,
            one_le_lambda := hΛ,
            presentation := hΛpres },
        neckInput := hneck ε Λ hε hε1 hΛ hΛpres,
        pieceInput := hpiece,
        cylinderInput := hcylinder ε Λ hε hε1 hΛ hΛpres,
        protectInput := hprotect ε Λ hε hε1 hΛ hΛpres }⟩

open DifferentialGeometry.Topology
  (componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor) in
theorem nonempty_globalStepInputs_of_uniformEpsilon_of_standardDiscard
    {p : Surgery.Topology.CutoffParameters} {τ d : ℝ} {k : ℕ} {DiscardedCutOpen : Type u → Prop}
    (hτ : 0 < τ) (huniform : HasUniformEpsilonSphericalFrontier.{u} τ)
    (hmodels : ∀ (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount),
      Surgery.Topology.GeometricCutoffRecord H i p → DiscardedCutOpen (H.event i).discarded.Carrier →
      (H.event i).discarded.toClosedOrientedManifold.componentwiseStandardFactor)
    (hneck : ∀ Λ : ℝ, 1 ≤ Λ →
      (∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
        Nonempty (TerminalCorePresentation.{u} D (1 / 2) Λ)) →
      historicalNeckRecognition.{u} τ (1 / 2) d k Λ)
    (hcylinder : ∀ Λ : ℝ, 1 ≤ Λ →
      (∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
        Nonempty (TerminalCorePresentation.{u} D (1 / 2) Λ)) →
      hornCylinderLimit.{u} (1 / 2) Λ)
    (hprotect : ∀ Λ : ℝ, 1 ≤ Λ →
      (∀ D : OneStepIncoming.{u}, τ ≤ D.endTime →
        Nonempty (TerminalCorePresentation.{u} D (1 / 2) Λ)) →
      protectionInput.{u} τ (1 / 2) Λ) :
    Nonempty (GlobalStepInputs.{u} p τ (1 / 2) d k DiscardedCutOpen) :=
  nonempty_globalStepInputs_of_uniformEpsilon hτ (by norm_num) (by norm_num) huniform hneck
    hcylinder hprotect (fun H i R hD =>
      componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor
        (H.event i).discarded.toClosedOrientedManifold (hmodels H i R hD))

end DifferentialGeometry.RicciFlow.Surgery.Contract

end
