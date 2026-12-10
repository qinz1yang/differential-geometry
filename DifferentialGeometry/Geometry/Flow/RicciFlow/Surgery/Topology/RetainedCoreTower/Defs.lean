module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EmptyHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.OpenCoreSubmanifold

public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}

@[expose] def _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCoreOpens (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) :
    TopologicalSpace.Opens X.trace.tubes.core :=
  ⟨X.trace.retainedCore, X.trace.retainedCore_isOpen⟩

end SmoothCutCapTransition

structure RetainedCoreEvent (P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℝ) where
  discarded : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}
  capped : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}
  transition : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q discarded capped
  incoming : P.IncomingSlab a s
  terminal : incoming.TerminalLimitMetric
  outputMetric : Q.Metric
  oldTerminal : C((transition.retainedCoreOpens : Type u), incoming.terminalRegularOpen)
  oldTerminal_eq : ∀ x : transition.retainedCoreOpens, (oldTerminal x).1 = x.1.1
  oldOutput : C((transition.retainedCoreOpens : Type u), Q.Carrier)
  oldOutput_eq : ∀ x : transition.retainedCoreOpens,
    transition.trace.presentation (transition.trace.capping.coreInclusion x.1) =
      Sum.inl (oldOutput x)
  old_metric_eq : letI := transition.coreOpensCharts transition.retainedCoreOpens
    ∀ (x : transition.retainedCoreOpens) (v w : TangentSpace (𝓡∂ 3) x),
      terminal.metric.inner (oldTerminal x)
          (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel oldTerminal x v)
          (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel oldTerminal x w) =
        outputMetric.inner (oldOutput x)
          (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel oldOutput x v)
          (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel oldOutput x w)
  every_child_meets_old : ∀ c : ConnectedComponents Q.Carrier,
    ∃ x : transition.retainedCoreOpens, ConnectedComponents.mk (oldOutput x) = c

namespace RetainedCoreEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

@[expose] def toMetricCutCapEvent (E : RetainedCoreEvent P Q a s) : EventData.MetricCutCapEvent P Q a s :=
  letI : ChartedSpace (EuclideanHalfSpace 3) E.transition.trace.tubes.core :=
    E.transition.coreCharts
  letI : IsManifold (𝓡∂ 3) ∞ E.transition.trace.tubes.core := E.transition.coreSmooth
  letI : CompactSpace E.transition.trace.tubes.core := E.transition.core_compact
  { discarded := E.discarded
    capped := E.capped
    transition := E.transition
    incoming := E.incoming
    terminal := E.terminal
    outputMetric := E.outputMetric
    old := E.transition.trace.retainedCore
    old_compact := (DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.isClopen_retainedCore E.transition.trace).isClosed.isCompact
    old_retained := subset_rfl
    oldCharts := E.transition.coreOpensCharts E.transition.retainedCoreOpens
    oldSmooth := TopologicalSpace.Opens.instIsManifoldSubtypeMem
      E.transition.retainedCoreOpens
    old_induced := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_restrictOpen
      (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel _ E.transition.core_induced E.transition.retainedCoreOpens
    oldTerminal := E.oldTerminal
    oldTerminal_eq := E.oldTerminal_eq
    oldOutput := E.oldOutput
    oldOutput_eq := E.oldOutput_eq
    old_metric_eq := E.old_metric_eq
    old_contains_outside := fun _ hx _ => hx
    every_child_meets_old := E.every_child_meets_old }

end RetainedCoreEvent

structure RetainedCoreHistory where
  horizon : ℝ
  horizon_nonneg : 0 ≤ horizon
  eventCount : ℕ
  time : Fin (eventCount + 1) → ℝ
  time_strictMono : StrictMono time
  time_zero : time 0 = 0
  time_le_horizon : time (Fin.last eventCount) ≤ horizon
  stage : Fin (eventCount + 1) → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}
  initialMetric : (i : Fin (eventCount + 1)) → (stage i).Metric
  coreEvent : (i : Fin eventCount) →
    RetainedCoreEvent (stage i.castSucc) (stage i.succ) (time i.castSucc) (time i.succ)
  event_initial : ∀ i : Fin eventCount,
    (coreEvent i).toMetricCutCapEvent.incoming.flow.metric (time i.castSucc) =
      initialMetric i.castSucc
  event_output : ∀ i : Fin eventCount,
    (coreEvent i).toMetricCutCapEvent.outputMetric = initialMetric i.succ
  finalSlab : time (Fin.last eventCount) < horizon →
    (stage (Fin.last eventCount)).ClosedSlab (time (Fin.last eventCount)) horizon
  horizon_slab_initial_metric : ∀ h : time (Fin.last eventCount) < horizon,
    (finalSlab h).flow.metric (time (Fin.last eventCount)) =
      initialMetric (Fin.last eventCount)

namespace RetainedCoreHistory

abbrev toHistory (H : RetainedCoreHistory.{u}) : EventData.ObservedHistory.{u} where
  horizon := H.horizon
  horizon_nonneg := H.horizon_nonneg
  eventCount := H.eventCount
  time := H.time
  time_strictMono := H.time_strictMono
  time_zero := H.time_zero
  time_le_horizon := H.time_le_horizon
  stage := H.stage
  initialMetric := H.initialMetric
  event := fun i => (H.coreEvent i).toMetricCutCapEvent
  event_initial := H.event_initial
  event_output := H.event_output
  finalSlab := H.finalSlab
  final_initial := H.horizon_slab_initial_metric

end RetainedCoreHistory

structure RetainedCoreObservationTower (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) where
  history : ℕ → RetainedCoreHistory.{u}
  horizon_eq : ∀ n : ℕ, (history n).horizon = (n : ℝ)
  initial : ∀ n : ℕ, InitialIdentification P g (history n).toHistory
  successor : ∀ n : ℕ, EventData.ObservedHistory.SamePresentation
    (((history (n + 1)).toHistory).restrict
      ⟨(n : ℝ), Nat.cast_nonneg n, by
        simp only [horizon_eq]
        exact_mod_cast Nat.le_succ n⟩)
      ((history n).toHistory)
  initial_successor : ∀ n : ℕ,
    HEq (((initial (n + 1)).restrict
      ⟨(n : ℝ), Nat.cast_nonneg n, by
        simp only [horizon_eq]
        exact_mod_cast Nat.le_succ n⟩)).map
      (initial n).map

namespace RetainedCoreObservationTower

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)

@[expose] def toObservationTower : ObservationTower P g where
  history := fun n => (T.history n).toHistory
  horizon_eq := T.horizon_eq
  initial := T.initial
  successor := T.successor
  initial_successor := T.initial_successor

end RetainedCoreObservationTower

namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf.restrict_prefix {H K : EventData.ObservedHistory.{u}}
    (h : H.IsPrefixOf K) {t : Icc (0 : ℝ) K.horizon} (ht : H.horizon ≤ t.1) :
    H.IsPrefixOf (K.restrict t) := by
  refine ⟨ht, ?_⟩
  have h1 := EventData.ObservedHistory.restrict_restrict K t ⟨H.horizon, H.horizon_nonneg, ht⟩
  have h2 := h.presentation
  have hs : (⟨H.horizon, H.horizon_nonneg, ht.trans t.2.2⟩ : Icc (0 : ℝ) K.horizon) =
      ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩ := Subtype.ext rfl
  rw [← hs] at h2
  exact h1.trans h2

end ObservedHistory

namespace RetainedCoreHistory

abbrev atZero (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : RetainedCoreHistory.{u} where
  horizon := 0
  horizon_nonneg := le_rfl
  eventCount := 0
  time := fun _ => 0
  time_strictMono := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    omega
  time_zero := rfl
  time_le_horizon := le_rfl
  stage := fun _ => P
  initialMetric := fun _ => g
  coreEvent i := Fin.elim0 i
  event_initial i := Fin.elim0 i
  event_output i := Fin.elim0 i
  finalSlab := fun h => False.elim ((lt_irrefl (0 : ℝ)) h)
  horizon_slab_initial_metric := fun h => False.elim ((lt_irrefl (0 : ℝ)) h)

@[expose] def emptyExtension (H : RetainedCoreHistory.{u})
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) : RetainedCoreHistory.{u} where
  horizon := B
  horizon_nonneg := H.horizon_nonneg.trans hB
  eventCount := H.eventCount
  time := H.time
  time_strictMono := H.time_strictMono
  time_zero := H.time_zero
  time_le_horizon := H.time_le_horizon.trans hB
  stage := H.stage
  initialMetric := H.initialMetric
  coreEvent := H.coreEvent
  event_initial := H.event_initial
  event_output := H.event_output
  finalSlab := fun h => (H.stage (Fin.last H.eventCount)).emptyClosedSlab
    (H.initialMetric (Fin.last H.eventCount)) h
  horizon_slab_initial_metric := fun _ => rfl

theorem toHistory_emptyExtension (H : RetainedCoreHistory.{u})
    [IsEmpty (H.stage (Fin.last H.eventCount)).Carrier]
    (B : ℝ) (hB : H.horizon ≤ B) :
    (H.emptyExtension B hB).toHistory = (H.toHistory).emptyExtension B hB := rfl

end RetainedCoreHistory

def initialIdentificationAtZero (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [IsEmpty P.Carrier]
    (g : P.Metric) : InitialIdentification P g (RetainedCoreHistory.atZero P g).toHistory where
  map := Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    ((RetainedCoreHistory.atZero P g).toHistory.stage 0).Carrier ∞
  positive := ⟨(Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((RetainedCoreHistory.atZero P g).toHistory.stage 0).Carrier ∞).contMDiff_toFun,
    fun x => isEmptyElim x⟩
  metric_eq := fun x => isEmptyElim x

namespace RetainedCoreObservationTower

@[expose] def empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier] (g : P.Metric) :
    RetainedCoreObservationTower P g :=
  letI : IsEmpty ((RetainedCoreHistory.atZero P g).stage
      (Fin.last (RetainedCoreHistory.atZero P g).eventCount)).Carrier := hP
  letI : IsEmpty ((RetainedCoreHistory.atZero P g).toHistory.stage
      (Fin.last (RetainedCoreHistory.atZero P g).toHistory.eventCount)).Carrier := hP
  { history := fun n => (RetainedCoreHistory.atZero P g).emptyExtension n (Nat.cast_nonneg n)
    horizon_eq := fun n => rfl
    initial := fun n => (initialIdentificationAtZero P g).emptyExtension n (Nat.cast_nonneg n)
    successor := fun n => by
      refine (EventData.ObservedHistory.emptyExtension_unique ((RetainedCoreHistory.atZero P g).toHistory) n
        (Nat.cast_nonneg n) _ ?_ ?_).symm
      · refine EventData.ObservedHistory.IsPrefixOf.restrict_prefix ?_ ?_
        · rw [RetainedCoreHistory.toHistory_emptyExtension]
          exact EventData.ObservedHistory.isPrefixOf_emptyExtension _ _ (Nat.cast_nonneg (n + 1))
        · exact Nat.cast_nonneg n
      · simp only [EventData.ObservedHistory.restrict_horizon]
    initial_successor := fun n => HEq.rfl }

end RetainedCoreObservationTower

end DifferentialGeometry.RicciFlow.Surgery.Topology
