module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricEvent

@[expose] public section

noncomputable section

open Bundle Manifold
open DifferentialGeometry.Topology (ClosedOrientedManifold FiniteCutCapTrace)
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

structure FiniteSurgeryHistory where
  eventCount : ℕ
  eventCount_pos : 0 < eventCount
  time : Fin (eventCount + 1) → ℝ
  time_strictMono : StrictMono time
  time_zero : time 0 = 0
  stage : Fin (eventCount + 1) → ClosedOrientedManifold.{u} 3
  initialMetric : (i : Fin (eventCount + 1)) → SmoothRiemannianMetric (𝓡 3) (stage i).Carrier
  event : (i : Fin eventCount) →
    MetricCutCapEvent (stage i.castSucc) (stage i.succ) (time i.castSucc) (time i.succ)
  event_initial : ∀ i : Fin eventCount,
    (event i).incoming.flow.metric (time i.castSucc) = initialMetric i.castSucc
  event_output : ∀ i : Fin eventCount, (event i).outputMetric = initialMetric i.succ

namespace FiniteSurgeryHistory

variable (H : FiniteSurgeryHistory.{u})

def cutCapTrace : FiniteCutCapTrace.{u} where
  eventCount := H.eventCount
  eventCount_pos := H.eventCount_pos
  stage := H.stage
  transition i := (H.event i).transition

def terminalTime : ℝ := H.time (Fin.last H.eventCount)

def extinctAt (T : ℝ) : Prop :=
  T = H.terminalTime ∧ IsEmpty (H.stage (Fin.last H.eventCount)).Carrier

def controlledBy
    (D : (M : ClosedOrientedManifold.{u} 3) → ConnectedComponents M.Carrier → Prop) : Prop :=
  H.cutCapTrace.controlledBy D

structure InitialIdentification (M : ClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) where
  diffeomorph : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (H.stage 0).Carrier
  orientation_preserving : diffeomorph.preservesOrientation M.orientation (H.stage 0).orientation
  metric_eq : ∀ x : M.Carrier, ∀ v w : TangentSpace (𝓡 3) x,
    (H.initialMetric 0).inner (diffeomorph x)
      (mfderiv (𝓡 3) (𝓡 3) diffeomorph x v)
      (mfderiv (𝓡 3) (𝓡 3) diffeomorph x w) = g.inner x v w

def InitialIdentification.cutCapIdentification
    {M : ClosedOrientedManifold.{u} 3} {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    (f : H.InitialIdentification M g) : H.cutCapTrace.InitialIdentification M :=
  ⟨f.diffeomorph, f.orientation_preserving⟩

end FiniteSurgeryHistory

end DifferentialGeometry.RicciFlow.Surgery

noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

abbrev FiniteSurgeryHistory :=
  {H : EventData.ObservedHistory.{u} // 0 < H.eventCount ∧ H.horizon = H.time (Fin.last H.eventCount)}

namespace ObservedHistory

variable (H : EventData.ObservedHistory.{u})

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.restrict_last_eventCount :
    (H.restrict (H.stageTime (Fin.last H.eventCount))).eventCount = H.eventCount := by
  rw [EventData.ObservedHistory.restrict_eventCount, EventData.ObservedHistory.stageTime, EventData.ObservedHistory.activeStage_at_time]
  rfl

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.toFiniteHistory (hn : 0 < H.eventCount) : FiniteSurgeryHistory.{u} := by
  let F := H.restrict (H.stageTime (Fin.last H.eventCount))
  have hc : F.eventCount = H.eventCount := H.restrict_last_eventCount
  refine ⟨F, hc ▸ hn, ?_⟩
  change H.time (Fin.last H.eventCount) =
    H.time (Fin.castLE _ (Fin.last F.eventCount))
  congr 1
  exact Fin.ext hc.symm

end ObservedHistory

namespace InitialIdentification

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {H : EventData.ObservedHistory.{u}}

def toFiniteHistory (A : InitialIdentification P g H) (hn : 0 < H.eventCount) :
    InitialIdentification P g (H.toFiniteHistory hn).1 := A.restrict _

end InitialIdentification

end DifferentialGeometry.RicciFlow.Surgery.Topology
