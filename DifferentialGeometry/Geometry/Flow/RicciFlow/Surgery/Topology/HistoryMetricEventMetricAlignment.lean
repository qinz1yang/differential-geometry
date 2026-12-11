module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryMetricEvent

public section

set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem incoming_metric_heq_of_retainedCoreEvent_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : RetainedCoreEvent P Q a s} {F : RetainedCoreEvent P' Q' a' s'}
    (h : HEq E F) (t : ℝ) :
    HEq (E.incoming.flow.metric t) (F.incoming.flow.metric t) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  have hEq : E = F := eq_of_heq h
  cases hEq
  exact HEq.rfl

private theorem heq_retainedCoreEvent_outputMetric
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : RetainedCoreEvent P Q a s} {F : RetainedCoreEvent P' Q' a' s'}
    (h : HEq E F) : HEq E.outputMetric F.outputMetric := by
  cases hP
  cases hQ
  cases ha
  cases hs
  have hEq : E = F := eq_of_heq h
  cases hEq
  exact HEq.rfl

namespace RetainedCoreHistory

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_extension_after_metricCutCapEvent_preserving_debit_with_metric_alignment
    (H : RetainedCoreHistory.{u}) (A : InitialIdentification P g H.toHistory)
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (v : ℝ) (F : Set E.incoming.terminalRegularOpen) (hF : IsCompact F)
    (hdebit : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
      ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F)
    (hcurvature : ∀ b : ℝ, 0 < b →
      (∀ x, InFixedHamiltonIveyRegion E.terminal.metric b x) →
      ∀ x, InFixedHamiltonIveyRegion E.outputMetric b x)
    (hscalar : ∀ B : ℝ, B ≤ 0 →
      (∀ x, B ≤ metricScalarAt E.terminal.metric x) →
      ∀ x, B ≤ metricScalarAt E.outputMetric x) :
    ∃ (K : RetainedCoreHistory.{u}) (B : InitialIdentification P g K.toHistory)
      (i : Fin K.eventCount),
      A.IsPrefixOf B ∧ s < K.horizon ∧ K.eventCount = H.eventCount + 1 ∧
      K.time (Fin.last K.eventCount) = s ∧ K.stage (Fin.last K.eventCount) = Q ∧
      HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
      i.val = H.eventCount ∧
      K.stage i.castSucc = H.stage (Fin.last H.eventCount) ∧
      K.time i.castSucc = H.time (Fin.last H.eventCount) ∧
      K.stage i.succ = Q ∧ K.time i.succ = s ∧
      HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
      HEq (K.initialMetric i.castSucc)
        (E.incoming.flow.metric (H.time (Fin.last H.eventCount))) ∧
      HEq (K.initialMetric i.succ) E.outputMetric ∧
      ∃ F' : Set (K.coreEvent i).incoming.terminalRegularOpen,
        HEq F' F ∧ IsCompact F' ∧
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
            (K.coreEvent i).outputMetric univ +
          ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F' ∧
        (∀ b : ℝ, 0 < b →
          (∀ x, InFixedHamiltonIveyRegion (K.coreEvent i).terminal.metric b x) →
          ∀ x, InFixedHamiltonIveyRegion (K.coreEvent i).outputMetric b x) ∧
        (∀ B₀ : ℝ, B₀ ≤ 0 →
          (∀ x, B₀ ≤ metricScalarAt (K.coreEvent i).terminal.metric x) →
          ∀ x, B₀ ≤ metricScalarAt (K.coreEvent i).outputMetric x) := by
  obtain ⟨K, B, hprefix, hhorizon, hcount, hend, hstage, hmetric,
    i, hi, hP, ha, hQ, hs, hE, hdebit'⟩ :=
    H.exists_extension_after_metricCutCapEvent_preserving_debit A htime E hOld hinit
      v F hF hdebit hcurvature hscalar
  refine ⟨K, B, i, hprefix, hhorizon, hcount, hend, hstage, hmetric,
    hi, hP, ha, hQ, hs, hE, ?_, ?_, hdebit'⟩
  · let D := E.toRetainedCoreEvent hOld
    have hsrcKD : HEq
        ((K.coreEvent i).incoming.flow.metric (K.time i.castSucc))
        (D.incoming.flow.metric (K.time i.castSucc)) :=
      incoming_metric_heq_of_retainedCoreEvent_heq hP hQ ha hs hE _
    have hsrcTime : HEq
        (D.incoming.flow.metric (K.time i.castSucc))
        (D.incoming.flow.metric (H.time (Fin.last H.eventCount))) :=
      heq_of_eq (congrArg (fun t : ℝ => D.incoming.flow.metric t) ha)
    have hsrc' : HEq
        ((K.coreEvent i).incoming.flow.metric (K.time i.castSucc))
        (E.incoming.flow.metric (H.time (Fin.last H.eventCount))) := by
      exact hsrcKD.trans (hsrcTime.trans HEq.rfl)
    have hsrcK : (K.coreEvent i).incoming.flow.metric (K.time i.castSucc) =
        K.initialMetric i.castSucc := K.event_initial i
    exact (heq_of_eq hsrcK.symm).trans hsrc'
  · have hout' : HEq (K.coreEvent i).outputMetric E.outputMetric :=
      heq_retainedCoreEvent_outputMetric hP hQ ha hs hE
    have houtK : (K.coreEvent i).outputMetric = K.initialMetric i.succ :=
      K.event_output i
    exact (heq_of_eq houtK.symm).trans hout'

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
