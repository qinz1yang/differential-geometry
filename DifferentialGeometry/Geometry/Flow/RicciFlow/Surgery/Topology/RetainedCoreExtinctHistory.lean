module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_poincare_controlled_extinction_of_retainedCoreHistory
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (H : RetainedCoreHistory.{u})
    (A : InitialIdentification
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H.toHistory)
    (hbfr : ∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing)
    (hctrl : ∀ i : Fin H.eventCount,
      (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  letI : Nonempty
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Carrier :=
    inferInstanceAs (Nonempty M.Carrier)
  exists_poincare_controlled_extinction_of_observedHistory
    (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H.toHistory A
    (fun i => (RetainedCoreEvent.toMetricCutCapEvent_hasCutCapCompletion (H.coreEvent i)
      (hbfr i)).some)
    (fun i =>
      RetainedCoreEvent.toMetricCutCapEvent_coreInclusionIsSmoothEmbedding (H.coreEvent i))
    (fun i => hctrl i)
    hempty

theorem RetainedCoreHistory.eventCount_pos_of_empty {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} [Nonempty P.Carrier] (H : RetainedCoreHistory.{u})
    (A : InitialIdentification P g H.toHistory)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) : 0 < H.eventCount :=
  @EventData.ObservedHistory.eventCount_pos_of_empty H.toHistory A.initial_nonempty hempty

namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isEmpty_stage_last_of_restrict_last {H : EventData.ObservedHistory.{u}}
    (t : Icc (0 : ℝ) H.horizon)
    (h : IsEmpty ((H.restrict t).stage (Fin.last (H.restrict t).eventCount)).Carrier) :
    IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  have he : (H.restrict t).stage (Fin.last (H.restrict t).eventCount) =
      H.stage (H.activeStage t) := rfl
  rw [he] at h
  have hlast : H.activeStage t = Fin.last H.eventCount := H.empty_stage_is_last (H.activeStage t)
  rw [hlast] at h
  exact h

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_isEmpty_stage_iff_isEmpty_last_stage (H : EventData.ObservedHistory.{u}) :
    (∃ j : Fin (H.eventCount + 1), IsEmpty (H.stage j).Carrier) ↔
      IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  refine ⟨?_, fun h => ⟨Fin.last H.eventCount, h⟩⟩
  rintro ⟨j, hj⟩
  have hlast : j = Fin.last H.eventCount := EventData.ObservedHistory.empty_stage_is_last H j
  rw [hlast] at hj
  exact hj

end ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.hasCutCapCompletion_of_boundaryFrameReversing
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (h : E.transition.boundaryFrameReversing) : E.hasCutCapCompletion :=
  ⟨E.transition.toSmoothCutCapCompletion h⟩

theorem RetainedCoreObservationTower.exists_retainedCoreHistory_extinct_of_towerExtinct
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    (hextinct : Extinction.Families.towerExtinct T.toObservationTower) :
    ∃ (H : RetainedCoreHistory.{u}) (_ : InitialIdentification P g H.toHistory),
      (∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin H.eventCount,
        (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  obtain ⟨b, hb, hempty⟩ := hextinct
  refine ⟨T.history (Nat.ceil b), T.initial (Nat.ceil b), ?_, ?_, ?_⟩
  · intro i
    exact hbfr (Nat.ceil b) i
  · intro i
    exact hctrl (Nat.ceil b) i
  · refine EventData.ObservedHistory.isEmpty_stage_last_of_restrict_last
      (H := (T.history (Nat.ceil b)).toHistory) ?_ ?_
    · refine ⟨b, hb, ?_⟩
      change b ≤ (T.history (Nat.ceil b)).horizon
      rw [T.horizon_eq]
      exact Nat.le_ceil b
    · simpa only [ObservationTower.observe, ObservationTower.atIndex,
        RetainedCoreObservationTower.toObservationTower] using hempty

end DifferentialGeometry.RicciFlow.Surgery.Topology
