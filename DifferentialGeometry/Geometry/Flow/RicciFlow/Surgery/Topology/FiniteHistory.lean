module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteHistory.Defs

public section

noncomputable section

open Bundle Manifold
open DifferentialGeometry.Topology (ClosedOrientedManifold FiniteCutCapTrace)
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

namespace FiniteSurgeryHistory

variable (H : FiniteSurgeryHistory.{u})

theorem stage_nonempty (i : Fin H.eventCount) : Nonempty (H.stage i.castSucc).Carrier :=
  (H.event i).transition.source_nonempty

theorem terminalTime_pos : 0 < H.terminalTime := by
  rw [← H.time_zero]
  apply H.time_strictMono
  exact H.eventCount_pos

theorem extinct_trace {T : ℝ} (h : H.extinctAt T) : H.cutCapTrace.extinct := h.2

end FiniteSurgeryHistory

end DifferentialGeometry.RicciFlow.Surgery

noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

variable (H : EventData.ObservedHistory.{u})

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eventCount_pos_of_empty [Nonempty (H.stage 0).Carrier]
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier] : 0 < H.eventCount := by
  apply Nat.pos_of_ne_zero
  intro hn
  have he : Fin.last H.eventCount = (0 : Fin (H.eventCount + 1)) := Fin.ext hn
  have hne : Nonempty (H.stage (Fin.last H.eventCount)).Carrier := he ▸ inferInstance
  exact not_nonempty_iff.mpr inferInstance hne

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.last_time_pos (hn : 0 < H.eventCount) : 0 < H.time (Fin.last H.eventCount) := by
  rw [← H.time_zero]
  exact H.time_strictMono (by simpa only [Fin.lt_def, Fin.val_zero, Fin.val_last] using hn)

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toFiniteHistory_eventCount (hn : 0 < H.eventCount) :
    (H.toFiniteHistory hn).1.eventCount = H.eventCount := H.restrict_last_eventCount

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toFiniteHistory_horizon (hn : 0 < H.eventCount) :
    (H.toFiniteHistory hn).1.horizon = H.time (Fin.last H.eventCount) := rfl

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toFiniteHistory_finalStage (hn : 0 < H.eventCount) :
    (H.toFiniteHistory hn).1.stage (Fin.last (H.toFiniteHistory hn).1.eventCount) =
      H.stage (Fin.last H.eventCount) := by
  change H.stage (Fin.castLE _ (Fin.last (H.toFiniteHistory hn).1.eventCount)) = _
  apply congrArg H.stage
  exact Fin.ext (H.toFiniteHistory_eventCount hn)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toFiniteHistory_isPrefixOf (hn : 0 < H.eventCount) :
    (H.toFiniteHistory hn).1.IsPrefixOf H := H.restrict_isPrefixOf _

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toFiniteHistory_discards
    (hn : 0 < H.eventCount) (D : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} → Prop)
    (hD : ∀ i : Fin H.eventCount, D (H.event i).discarded) :
    ∀ i : Fin (H.toFiniteHistory hn).1.eventCount,
      D ((H.toFiniteHistory hn).1.event i).discarded := by
  intro i
  exact hD (Fin.castLE _ i)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_extinct_finiteHistory [Nonempty (H.stage 0).Carrier]
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier] :
    ∃ F : FiniteSurgeryHistory.{u},
      F.1 = H.restrict (H.stageTime (Fin.last H.eventCount)) ∧
      F.1.eventCount = H.eventCount ∧
      F.1.horizon = H.time (Fin.last H.eventCount) ∧
      0 < F.1.horizon ∧ F.1.horizon ≤ H.horizon ∧
      IsEmpty (F.1.stage (Fin.last F.1.eventCount)).Carrier := by
  let hn := H.eventCount_pos_of_empty
  refine ⟨H.toFiniteHistory hn, rfl, H.toFiniteHistory_eventCount hn, rfl,
    H.last_time_pos hn, H.time_le_horizon, ?_⟩
  rw [H.toFiniteHistory_finalStage hn]
  infer_instance

end ObservedHistory

namespace InitialIdentification

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {H : EventData.ObservedHistory.{u}}

theorem initial_nonempty (A : InitialIdentification P g H) [Nonempty P.Carrier] :
    Nonempty (H.stage 0).Carrier := Nonempty.map A.map inferInstance

@[simp] theorem toFiniteHistory_map (A : InitialIdentification P g H)
    (hn : 0 < H.eventCount) : (A.toFiniteHistory hn).map = A.map := rfl

theorem toFiniteHistory_isPrefixOf (A : InitialIdentification P g H)
    (hn : 0 < H.eventCount) : (A.toFiniteHistory hn).IsPrefixOf A :=
  A.restrict_isPrefixOf _

end InitialIdentification

end DifferentialGeometry.RicciFlow.Surgery.Topology
