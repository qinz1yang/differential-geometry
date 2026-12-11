module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.MarkedContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SlabCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
set_option autoImplicit false
noncomputable section
open Set
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

structure ConcatenationLayer
    (H : RetainedCoreHistory.{u}) (K : RetainedCoreHistory.{u})
    (i : Fin (K.eventCount + 1)) where
  history : RetainedCoreHistory.{u}
  isPrefix : H.toHistory.IsPrefixOf history.toHistory
  count_eq : history.eventCount = H.eventCount + i.val
  stage_eq : history.stage (Fin.last history.eventCount) = K.stage i
  time_eq : history.time (Fin.last history.eventCount) =
    K.time i + H.time (Fin.last H.eventCount)
  metric_heq : HEq (history.initialMetric (Fin.last history.eventCount)) (K.initialMetric i)
  control : HistoryEventControl history
  horizon_le : history.horizon ≤ max H.horizon
    (K.time i + H.time (Fin.last H.eventCount))

def concatenationLayerZero
    (H : RetainedCoreHistory.{u}) (K : RetainedCoreHistory.{u})
    (hH : HistoryEventControl H)
    (hs : K.stage 0 = H.stage (Fin.last H.eventCount))
    (hm : HEq (K.initialMetric 0) (H.initialMetric (Fin.last H.eventCount))) :
    ConcatenationLayer H K 0 where
  history := H
  isPrefix := EventData.ObservedHistory.IsPrefixOf.refl _
  count_eq := by simp
  stage_eq := hs.symm
  time_eq := by rw [K.time_zero,zero_add]
  metric_heq := hm.symm
  control := hH
  horizon_le := le_max_left _ _

def concatenationLayerSucc
    {H : RetainedCoreHistory.{u}} {K : RetainedCoreHistory.{u}}
    (hK : HistoryEventControl K) (i : Fin K.eventCount)
    (L : ConcatenationLayer H K i.castSucc) : ConcatenationLayer H K i.succ := by
  let c := H.time (Fin.last H.eventCount)
  let E₀ := translateRetainedCoreEvent (K.coreEvent i) c
  let E := RetainedCoreEvent.transport L.stage_eq.symm rfl L.time_eq.symm rfl E₀
  have hinit : E.incoming.flow.metric
      (L.history.time (Fin.last L.history.eventCount)) =
      L.history.initialMetric (Fin.last L.history.eventCount) := by
    apply eq_of_heq
    exact (RetainedCoreEvent.transport_incoming_metric_heq L.stage_eq.symm rfl
      L.time_eq.symm rfl E₀ (L.history.time (Fin.last L.history.eventCount))).trans
      ((heq_of_eq (congrArg (fun t => E₀.incoming.flow.metric t) L.time_eq)).trans
      ((heq_of_eq (translated_event_initial (K.coreEvent i) c)).trans
      ((heq_of_eq (K.event_initial i)).trans L.metric_heq.symm)))
  have hE : SurgeryEventControl E := event_control_transport _ _ _ _ E₀
    (event_control_translate (K.coreEvent i) (hK i) c)
  let J := L.history.appendEvent E.incoming.lt E hinit
  have ht : J.time (Fin.last J.eventCount) = K.time i.succ + c :=
    L.history.appendEvent_time_last E.incoming.lt E hinit
  exact {
    history := J
    isPrefix := L.isPrefix.trans (singular_event_preserves_prefix L.history E hinit hE.1)
    count_eq := by
      change L.history.eventCount+1 = H.eventCount+i.succ.val
      rw [L.count_eq]
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega
    stage_eq := L.history.appendEvent_stage_last E.incoming.lt E hinit
    time_eq := ht
    metric_heq := (L.history.appendEvent_initialMetric_last_heq E.incoming.lt E hinit).trans
      ((RetainedCoreEvent.transport_outputMetric_heq L.stage_eq.symm rfl
        L.time_eq.symm rfl E₀).trans (heq_of_eq (K.event_output i)))
    control := history_control_append L.history L.control E hinit hE
    horizon_le := le_max_right _ _ }

theorem concatenation_layers
    (H : RetainedCoreHistory.{u}) (K : RetainedCoreHistory.{u})
    (hH : HistoryEventControl H) (hK : HistoryEventControl K)
    (hs : K.stage 0 = H.stage (Fin.last H.eventCount))
    (hm : HEq (K.initialMetric 0) (H.initialMetric (Fin.last H.eventCount))) :
    ∀ i : Fin (K.eventCount+1), Nonempty (ConcatenationLayer H K i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨concatenationLayerZero H K hH hs hm⟩
  | succ i ih => exact ⟨concatenationLayerSucc hK i (Classical.choice ih)⟩

end DifferentialGeometry.RicciFlow.Surgery
end
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

def castClosedSlab {P P' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b a' b' : ℝ}
    (hP : P = P') (ha : a = a') (hb : b = b') (S : P.ClosedSlab a b) :
    P'.ClosedSlab a' b' := by
  cases hP
  cases ha
  cases hb
  exact S

theorem transport_closed_metric {P P' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b a' b' : ℝ}
    (hP : P = P') (ha : a = a') (hb : b = b') (S : P.ClosedSlab a b) (t : ℝ) :
    HEq ((castClosedSlab hP ha hb S).flow.metric t) (S.flow.metric t) := by
  cases hP
  cases ha
  cases hb
  exact HEq.rfl

theorem finite_history_concatenation
    (H : RetainedCoreHistory.{u}) (K : RetainedCoreHistory.{u})
    (hH : HistoryEventControl H) (hK : HistoryEventControl K)
    (hs : K.stage 0 = H.stage (Fin.last H.eventCount))
    (hm : HEq (K.initialMetric 0) (H.initialMetric (Fin.last H.eventCount)))
    (hB : H.horizon ≤ K.horizon + H.time (Fin.last H.eventCount)) :
    ∃ J : RetainedCoreHistory.{u},
      H.toHistory.IsPrefixOf J.toHistory ∧
      J.horizon = K.horizon + H.time (Fin.last H.eventCount) ∧
      J.eventCount = H.eventCount + K.eventCount ∧ HistoryEventControl J ∧
      J.stage (Fin.last J.eventCount) = K.stage (Fin.last K.eventCount) ∧
      HEq (J.initialMetric (Fin.last J.eventCount)) (K.initialMetric (Fin.last K.eventCount)) := by
  let L := Classical.choice (concatenation_layers H K hH hK hs hm (Fin.last K.eventCount))
  let c := H.time (Fin.last H.eventCount)
  have hhor : L.history.horizon ≤ K.horizon+c :=
    L.horizon_le.trans (max_le hB (by linarith [K.time_le_horizon]))
  rcases K.time_le_horizon.lt_or_eq with ht | ht
  · let S₀ := (K.finalSlab ht).timeTranslate c
    let S := castClosedSlab L.stage_eq.symm L.time_eq.symm rfl S₀
    have hi : S.flow.metric (L.history.time (Fin.last L.history.eventCount)) =
        L.history.initialMetric (Fin.last L.history.eventCount) := by
      apply eq_of_heq
      exact (transport_closed_metric L.stage_eq.symm L.time_eq.symm rfl S₀ _).trans
        ((heq_of_eq (congrArg (fun t => S₀.flow.metric t) L.time_eq)).trans
        ((heq_of_eq ((K.finalSlab ht).timeTranslate_initial_metric c)).trans
        ((heq_of_eq (K.horizon_slab_initial_metric ht)).trans L.metric_heq.symm)))
    let J := L.history.extendHorizon (K.horizon+c) hhor S hi
    refine ⟨J,L.isPrefix.trans (closed_extension_preserves_prefix L.history hhor S hi),
      rfl,L.count_eq,history_control_extend L.history L.control hhor S hi,
      L.stage_eq,L.metric_heq⟩
  · have heq : L.history.horizon = K.horizon+c := by
      apply le_antisymm hhor
      rw [← ht,← L.time_eq]
      exact L.history.time_le_horizon
    exact ⟨L.history,L.isPrefix,heq,L.count_eq,L.control,L.stage_eq,L.metric_heq⟩

theorem marked_finite_history_concatenation {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (H : RetainedCoreHistory.{u}) (A : InitialIdentification P g H.toHistory)
    (K : RetainedCoreHistory.{u}) (hH : HistoryEventControl H) (hK : HistoryEventControl K)
    (hs : K.stage 0 = H.stage (Fin.last H.eventCount))
    (hm : HEq (K.initialMetric 0) (H.initialMetric (Fin.last H.eventCount)))
    (hB : H.horizon ≤ K.horizon + H.time (Fin.last H.eventCount)) :
    ∃ (J : RetainedCoreHistory.{u}) (A' : InitialIdentification P g J.toHistory),
      A.IsPrefixOf A' ∧ J.horizon = K.horizon + H.time (Fin.last H.eventCount) ∧
      J.eventCount = H.eventCount + K.eventCount ∧ HistoryEventControl J ∧
      ∀ i, DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (J.coreEvent i).toMetricCutCapEvent := by
  obtain ⟨J,hp,hj,hn,hc,-,-⟩ := finite_history_concatenation H K hH hK hs hm hB
  obtain ⟨A',ha⟩ := marking_of_prefix A hp
  exact ⟨J,A',ha,hj,hn,hc,fun i => controlled_event_geometry (J.coreEvent i) (hc i)⟩

end DifferentialGeometry.RicciFlow.Surgery
