module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.CompactTerminalMetricEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryMetricEventMetricAlignment

@[expose] public section

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem compact_volume_of_terminal_heq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G G' : P.IncomingSlab a s) (L : G.TerminalLimitMetric) (L' : G'.TerminalLimitMetric)
    (hG : G = G') (hL : HEq L L') (g : Q.Metric)
    (hvol : ∃ F : Set G'.terminalRegularOpen, IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier g univ ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G'.terminalRegularOpen L'.metric F) :
    ∃ F : Set G.terminalRegularOpen, IsCompact F ∧
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier g univ ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric F := by
  cases hG
  cases eq_of_heq hL
  exact hvol

theorem exists_extension_of_compact_low_components
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (H : RetainedCoreHistory.{u}) (A : InitialIdentification P g H.toHistory)
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    (D : OneStepIncoming.{u})
    (hstage : H.stage (Fin.last H.eventCount) = D.stage)
    (hstart : H.time (Fin.last H.eventCount) = D.startTime)
    (hinit : HEq (D.slab.flow.metric D.startTime) (H.initialMetric (Fin.last H.eventCount)))
    (hcompact : ∀ x : D.slab.terminalRegularOpen,
      metricScalarAt D.terminal.metric x ≤
        ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime) ^ 2)⁻¹ →
      IsCompact (connectedComponent x)) :
    ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Q D.startTime D.endTime)
      (hOld : E.old = E.transition.trace.retainedCore),
      E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
      IsEmpty E.transition.trace.tubes.Index ∧ E.transition.boundaryFrameReversing ∧
      (∀ x : D.slab.terminalRegularOpen,
        metricScalarAt D.terminal.metric x ≤
          ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime) ^ 2)⁻¹ →
        x.val ∈ interior ((Subtype.val : E.transition.trace.tubes.core → D.stage.Carrier) '' E.old)) ∧
      (∀ c : ConnectedComponents E.transition.trace.tubes.core,
        (∃ y : E.transition.trace.tubes.core,
          ConnectedComponents.mk y = c ∧ y ∈ E.transition.trace.retainedCore) →
        ∃ x : D.slab.terminalRegularOpen, ∃ hx : x.val ∈ E.transition.trace.tubes.core,
          ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧
            metricScalarAt D.terminal.metric x ≤
              ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime) ^ 2)⁻¹) ∧
      ∃ (K : RetainedCoreHistory.{u}) (B : InitialIdentification P g K.toHistory)
        (i : Fin K.eventCount),
        A.IsPrefixOf B ∧ D.endTime < K.horizon ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Q ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Q ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        HEq (K.initialMetric i.castSucc) (D.slab.flow.metric D.startTime) ∧
        HEq (K.initialMetric i.succ) E.outputMetric ∧
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
              (K.coreEvent i).terminal.metric F ∧
          (∀ b : ℝ, 0 < b →
            (∀ x, InFixedHamiltonIveyRegion (K.coreEvent i).terminal.metric b x) →
            ∀ x, InFixedHamiltonIveyRegion (K.coreEvent i).outputMetric b x) ∧
          (∀ L : ℝ, L ≤ 0 →
            (∀ x, L ≤ metricScalarAt (K.coreEvent i).terminal.metric x) →
            ∀ x, L ≤ metricScalarAt (K.coreEvent i).outputMetric x) := by
  cases D with
  | mk stage startTime endTime hnonneg hlt slab terminal singular parameters =>
    cases hstage
    cases hstart
    let D : OneStepIncoming := ⟨_, _, endTime, hnonneg, hlt, slab, terminal, singular, parameters⟩
    obtain ⟨Q, E, hG, hL, hempty, hOld, hbfr, hcurvature, hscalar, hprotected, hmeets, hvol⟩ :=
      exists_metricCutCapEvent_of_compact_low_components D hcompact
    have hvolE := compact_volume_of_terminal_heq E.incoming D.slab E.terminal D.terminal
      hG hL E.outputMetric hvol
    obtain ⟨F, hF, hvolF⟩ := hvolE
    have hinitE : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount) := by
      rw [hG]
      exact eq_of_heq hinit
    have hdebit : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
        ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * 0) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F := by
      simpa using hvolF
    obtain ⟨K, B, i, hprefix, hhorizon, hcount, hend, hout, hmetric, hi, hsource, htimeSource,
      htarget, htimeTarget, hevent, hmetricSource, hmetricTarget, F', hF'eq, hF', hdebit',
      hcurvature', hscalar'⟩ :=
      H.exists_extension_after_metricCutCapEvent_preserving_debit_with_metric_alignment
        A htime E hOld hinitE 0 F hF hdebit hcurvature hscalar
    refine ⟨Q, E, hOld, hG, hL, hempty, hbfr, hprotected, hmeets,
      K, B, i, hprefix, hhorizon, hcount, hend, hout, hmetric, hi, hsource, htimeSource,
      htarget, htimeTarget, hevent, ?_, hmetricTarget, F', hF', ?_, hcurvature', hscalar'⟩
    · have hGmetric : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
          slab.flow.metric (H.time (Fin.last H.eventCount)) := by
        exact congrArg (fun G => G.flow.metric (H.time (Fin.last H.eventCount))) hG
      exact hmetricSource.trans (heq_of_eq hGmetric)
    · simpa using hdebit'

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
end

noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.CutoffParameters.withCoreProtectedRadius (p : Surgery.Topology.CutoffParameters) : Surgery.Topology.CutoffParameters :=
  { p with protectedRadius := fun t => p.delta t * p.neckRadius t
           protectedRadius_pos := fun t ht => mul_pos (p.delta_pos t ht) (p.neckRadius_pos t ht) }

namespace GeometricCutoffRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.nonempty_of_coreEvent_heq
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {H : Surgery.Topology.RetainedCoreHistory.{u}} {i : Fin H.eventCount}
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s)
    (hP : H.stage i.castSucc = P) (hQ : H.stage i.succ = Q)
    (ha : H.time i.castSucc = a) (hs : H.time i.succ = s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hE : HEq (H.coreEvent i) (E.toRetainedCoreEvent hOld))
    (p : Surgery.Topology.CutoffParameters) (hindex : IsEmpty E.transition.trace.tubes.Index)
    (hsingular : E.incoming.SingularEndpoint)
    (hprotected : ∀ x : E.incoming.terminalRegularOpen,
      metricScalarAt E.terminal.metric x ≤ ((p.protectedRadius s) ^ 2)⁻¹ →
      x.val ∈ interior (Subtype.val '' E.transition.trace.retainedCore))
    (hmeets : ∀ c : ConnectedComponents E.transition.trace.tubes.core,
      (∃ x : E.transition.trace.tubes.core,
        ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
      ∃ x : E.incoming.terminalRegularOpen,
        ∃ hx : x.val ∈ E.transition.trace.tubes.core,
          ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧
            metricScalarAt E.terminal.metric x ≤ ((p.protectedRadius s) ^ 2)⁻¹)
    (hcurvature : ∀ a : ℝ, 0 < a →
      (∀ x : (H.coreEvent i).incoming.terminalRegularOpen,
        Surgery.Topology.InFixedHamiltonIveyRegion (H.coreEvent i).terminal.metric a x) →
      ∀ x : (H.stage i.succ).Carrier,
        Surgery.Topology.InFixedHamiltonIveyRegion (H.coreEvent i).outputMetric a x)
    (hscalar : ∀ L : ℝ, L ≤ 0 →
      (∀ x : (H.coreEvent i).incoming.terminalRegularOpen,
        L ≤ metricScalarAt (H.coreEvent i).terminal.metric x) →
      ∀ x : (H.stage i.succ).Carrier,
        L ≤ metricScalarAt (H.coreEvent i).outputMetric x) :
    Nonempty (Surgery.Topology.GeometricCutoffRecord H.toHistory i p) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  have heq := eq_of_heq hE
  have _hi : IsEmpty (H.toHistory.event i).transition.trace.tubes.Index := by
    change IsEmpty (H.coreEvent i).transition.trace.tubes.Index
    rw [heq]
    exact hindex
  refine ⟨Surgery.Topology.GeometricCutoffRecord.ofEmptyIndex ?_ ?_ ?_ ?_ ?_⟩
  · change (H.coreEvent i).incoming.SingularEndpoint
    rw [heq]
    exact hsingular
  · change ∀ x : (H.coreEvent i).incoming.terminalRegularOpen,
      metricScalarAt (H.coreEvent i).terminal.metric x ≤
        ((p.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
      x.val ∈ interior (Subtype.val '' (H.coreEvent i).transition.trace.retainedCore)
    rw [heq]
    exact hprotected
  · change ∀ c : ConnectedComponents (H.coreEvent i).transition.trace.tubes.core,
      (∃ x : (H.coreEvent i).transition.trace.tubes.core,
        ConnectedComponents.mk x = c ∧ x ∈ (H.coreEvent i).transition.trace.retainedCore) →
      ∃ x : (H.coreEvent i).incoming.terminalRegularOpen,
        ∃ hx : x.val ∈ (H.coreEvent i).transition.trace.tubes.core,
          ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧
            metricScalarAt (H.coreEvent i).terminal.metric x ≤
              ((p.protectedRadius (H.time i.succ)) ^ 2)⁻¹
    rw [heq]
    exact hmeets
  · exact hcurvature
  · exact hscalar

end GeometricCutoffRecord

private theorem terminal_scalar_fields_of_eq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s r : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) (G : P.IncomingSlab a s)
    (L : G.TerminalLimitMetric) (hG : E.incoming = G) (hL : HEq E.terminal L)
    (hprotected : ∀ x : G.terminalRegularOpen, metricScalarAt L.metric x ≤ (r ^ 2)⁻¹ →
      x.val ∈ interior (Subtype.val '' E.transition.trace.retainedCore))
    (hmeets : ∀ c : ConnectedComponents E.transition.trace.tubes.core,
      (∃ x : E.transition.trace.tubes.core,
        ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
      ∃ x : G.terminalRegularOpen, ∃ hx : x.val ∈ E.transition.trace.tubes.core,
        ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt L.metric x ≤ (r ^ 2)⁻¹) :
    (∀ x : E.incoming.terminalRegularOpen,
      metricScalarAt E.terminal.metric x ≤ (r ^ 2)⁻¹ →
      x.val ∈ interior (Subtype.val '' E.transition.trace.retainedCore)) ∧
    (∀ c : ConnectedComponents E.transition.trace.tubes.core,
      (∃ x : E.transition.trace.tubes.core,
        ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
      ∃ x : E.incoming.terminalRegularOpen, ∃ hx : x.val ∈ E.transition.trace.tubes.core,
        ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧
          metricScalarAt E.terminal.metric x ≤ (r ^ 2)⁻¹) := by
  cases hG
  cases eq_of_heq hL
  exact ⟨hprotected, hmeets⟩

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.exists_extension_geometricCutoffRecord_of_compact_low_components
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (H : Surgery.Topology.RetainedCoreHistory.{u}) (A : Surgery.Topology.InitialIdentification P g H.toHistory)
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    (D : OneStepIncoming.{u})
    (hstage : H.stage (Fin.last H.eventCount) = D.stage)
    (hstart : H.time (Fin.last H.eventCount) = D.startTime)
    (hinit : HEq (D.slab.flow.metric D.startTime)
      (H.initialMetric (Fin.last H.eventCount)))
    (hcompact : ∀ x : D.slab.terminalRegularOpen,
      metricScalarAt D.terminal.metric x ≤
        ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime) ^ 2)⁻¹ →
      IsCompact (connectedComponent x)) :
    ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Q D.startTime D.endTime)
      (hOld : E.old = E.transition.trace.retainedCore),
      E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
      IsEmpty E.transition.trace.tubes.Index ∧ E.transition.boundaryFrameReversing ∧
      ∃ (K : Surgery.Topology.RetainedCoreHistory.{u}) (B : Surgery.Topology.InitialIdentification P g K.toHistory)
        (i : Fin K.eventCount),
        A.IsPrefixOf B ∧ D.endTime < K.horizon ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧
        K.stage (Fin.last K.eventCount) = Q ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧
        K.time i.castSucc = D.startTime ∧ K.stage i.succ = Q ∧
        K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        HEq (K.initialMetric i.castSucc) (D.slab.flow.metric D.startTime) ∧
        HEq (K.initialMetric i.succ) E.outputMetric ∧
        Nonempty (Surgery.Topology.GeometricCutoffRecord K.toHistory i D.parameters.withCoreProtectedRadius) ∧
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
              (K.coreEvent i).terminal.metric F := by
  obtain ⟨Q, E, hOld, hG, hL, hindex, hbfr, hprotected, hmeets,
    K, B, i, hprefix, hhorizon, hcount, hlastTime, hlastStage, hlastMetric,
    hi, hsource, hsourceTime, htarget, htargetTime, hE, hmetricIn, hmetricOut,
    F, hF, hvol, hcurvature, hscalar⟩ :=
    H.exists_extension_of_compact_low_components A htime D hstage hstart hinit hcompact
  refine ⟨Q, E, hOld, hG, hL, hindex, hbfr, K, B, i, hprefix, hhorizon, hcount,
    hlastTime, hlastStage, hlastMetric, hi, hsource, hsourceTime, htarget, htargetTime,
    hE, hmetricIn, hmetricOut, ?_, F, hF, hvol⟩
  have hfields := terminal_scalar_fields_of_eq E D.slab D.terminal hG hL
    (by simpa only [hOld] using hprotected) hmeets
  apply Surgery.Topology.GeometricCutoffRecord.nonempty_of_coreEvent_heq E hsource htarget
    hsourceTime htargetTime hOld hE D.parameters.withCoreProtectedRadius hindex
  · rw [hG]
    exact D.singular
  · exact hfields.1
  · exact hfields.2
  · exact hcurvature
  · exact hscalar

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Contract
