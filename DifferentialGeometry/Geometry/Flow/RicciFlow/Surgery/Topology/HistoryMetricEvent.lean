module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreMetricEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerBookkeeping
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ClosedEndExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.ReducedVolumeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryEventVolumeBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MaximalSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.CompactFlowExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyCurvatureBound

@[expose] public section

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem compact_debit_preservation_of_heq
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : RetainedCoreEvent P Q a s) (E' : RetainedCoreEvent P' Q' a' s')
    (hE : HEq E' E) (v : ℝ) (F : Set E.incoming.terminalRegularOpen)
    (hF : IsCompact F)
    (hdebit : riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ +
      ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F)
    (hcurvature : ∀ b : ℝ, 0 < b →
      (∀ x, InFixedHamiltonIveyRegion E.terminal.metric b x) →
      ∀ x, InFixedHamiltonIveyRegion E.outputMetric b x)
    (hscalar : ∀ B : ℝ, B ≤ 0 →
      (∀ x, B ≤ metricScalarAt E.terminal.metric x) →
      ∀ x, B ≤ metricScalarAt E.outputMetric x) :
    ∃ F' : Set E'.incoming.terminalRegularOpen,
      HEq F' F ∧ IsCompact F' ∧
      riemannianVolumeMeasure ThreeModel Q'.Carrier E'.outputMetric univ +
        ENNReal.ofReal ((Nat.card E'.transition.trace.tubes.Index : ℝ) * v) ≤
        riemannianVolumeMeasure ThreeModel E'.incoming.terminalRegularOpen E'.terminal.metric F' ∧
      (∀ b : ℝ, 0 < b →
        (∀ x, InFixedHamiltonIveyRegion E'.terminal.metric b x) →
        ∀ x, InFixedHamiltonIveyRegion E'.outputMetric b x) ∧
      (∀ B : ℝ, B ≤ 0 →
        (∀ x, B ≤ metricScalarAt E'.terminal.metric x) →
        ∀ x, B ≤ metricScalarAt E'.outputMetric x) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  have hEE : E' = E := eq_of_heq hE
  cases hEE
  exact ⟨F, HEq.rfl, hF, hdebit, hcurvature, hscalar⟩

namespace RetainedCoreHistory

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem exists_extension_after_metricCutCapEvent_with_source (H : RetainedCoreHistory.{u})
    (A : InitialIdentification P g H.toHistory)
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    ∃ (K : RetainedCoreHistory.{u}) (B : InitialIdentification P g K.toHistory),
      A.IsPrefixOf B ∧ s < K.horizon ∧ K.eventCount = H.eventCount + 1 ∧
      K.time (Fin.last K.eventCount) = s ∧ K.stage (Fin.last K.eventCount) = Q ∧
      HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
      ∃ i : Fin K.eventCount, i.val = H.eventCount ∧
        K.stage i.castSucc = H.stage (Fin.last H.eventCount) ∧
        K.time i.castSucc = H.time (Fin.last H.eventCount) ∧
        K.stage i.succ = Q ∧ K.time i.succ = s ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) := by
  let F := E.toRetainedCoreEvent hOld
  let J := H.appendEvent E.incoming.lt F hinit
  have hJs : J.time (Fin.last J.eventCount) = s := H.appendEvent_time_last E.incoming.lt F hinit
  have hJtime : J.time (Fin.last J.eventCount) = J.horizon := hJs
  have hHJ : H.toHistory.IsPrefixOf J.toHistory :=
    H.appendEvent_isPrefixOf E.incoming.lt F hinit (htime ▸ E.incoming.lt)
      (H.appendEventCompatible_of_time_eq_horizon F htime)
  obtain ⟨b, hsb, S, hS⟩ := exists_closedSlab_of_metric
    (J.stage (Fin.last J.eventCount)) (J.initialMetric (Fin.last J.eventCount))
    (J.time (Fin.last J.eventCount))
  have hJb : J.horizon ≤ b := hJtime ▸ hsb.le
  let K := J.extendHorizon b hJb S hS
  have hJK : J.toHistory.IsPrefixOf K.toHistory :=
    J.extendHorizon_isPrefixOf_of_time_eq_horizon b hJb S hS hJtime
  have hstage : K.toHistory.stage 0 = H.toHistory.stage 0 :=
    H.appendEvent_stage_castSucc E.incoming.lt F hinit 0
  have hmetric : HEq (K.toHistory.initialMetric 0) (H.toHistory.initialMetric 0) :=
    H.appendEvent_initialMetric_castSucc_heq E.incoming.lt F hinit 0
  let B := A.ofStageZero hstage hmetric
  refine ⟨K, B, ⟨hHJ.trans hJK, (A.map_of_stageZero_heq hstage hmetric).symm⟩,
    hJs ▸ hsb, rfl, hJs, H.appendEvent_stage_last E.incoming.lt F hinit,
    H.appendEvent_initialMetric_last_heq E.incoming.lt F hinit, Fin.last H.eventCount, rfl,
    H.appendEvent_stage_castSucc E.incoming.lt F hinit (Fin.last H.eventCount),
    H.appendEvent_time_castSucc E.incoming.lt F hinit (Fin.last H.eventCount),
    H.appendEvent_stage_last E.incoming.lt F hinit,
    H.appendEvent_time_last E.incoming.lt F hinit, ?_⟩
  change HEq ((H.appendEvent E.incoming.lt F hinit).coreEvent (Fin.last H.eventCount)) F
  refine (heq_of_eq (H.appendEvent_coreEvent_last E.incoming.lt F hinit)).trans ?_
  change HEq (H.extendCoreEventLast F) F
  unfold extendCoreEventLast
  have ht {P₁ Q₁ P₂ Q₂ : OrientedThreeStage.{u}} {a₁ s₁ a₂ s₂ : ℝ}
      (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (ha : a₁ = a₂) (hs : s₁ = s₂)
      (D : RetainedCoreEvent P₁ Q₁ a₁ s₁) :
      HEq (RetainedCoreEvent.transport hP hQ ha hs D) D := by
    cases hP
    cases hQ
    cases ha
    cases hs
    exact HEq.rfl
  exact ht _ _ _ _ F

theorem exists_extension_after_metricCutCapEvent (H : RetainedCoreHistory.{u})
    (A : InitialIdentification P g H.toHistory)
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    ∃ (K : RetainedCoreHistory.{u}) (B : InitialIdentification P g K.toHistory),
      A.IsPrefixOf B ∧ s < K.horizon ∧ K.eventCount = H.eventCount + 1 ∧
      K.time (Fin.last K.eventCount) = s ∧ K.stage (Fin.last K.eventCount) = Q ∧
      HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
      ∃ i : Fin K.eventCount, i.val = H.eventCount ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) := by
  obtain ⟨K,B,hprefix,horizon,hcount,htime',hstage,hmetric,i,hi,_,_,_,_,hevent⟩ :=
    H.exists_extension_after_metricCutCapEvent_with_source A htime E hOld hinit
  exact ⟨K,B,hprefix,horizon,hcount,htime',hstage,hmetric,i,hi,hevent⟩

theorem exists_extension_after_metricCutCapEvent_preserving_debit
    (H : RetainedCoreHistory.{u}) (A : InitialIdentification P g H.toHistory)
    (htime : H.time (Fin.last H.eventCount) = H.horizon)
    {Q : OrientedThreeStage.{u}} {s : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (v : ℝ) (F : Set E.incoming.terminalRegularOpen) (hF : IsCompact F)
    (hdebit : riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ +
      ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F)
    (hcurvature : ∀ b : ℝ, 0 < b →
      (∀ x, InFixedHamiltonIveyRegion E.terminal.metric b x) →
      ∀ x, InFixedHamiltonIveyRegion E.outputMetric b x)
    (hscalar : ∀ B : ℝ, B ≤ 0 →
      (∀ x, B ≤ metricScalarAt E.terminal.metric x) →
      ∀ x, B ≤ metricScalarAt E.outputMetric x) :
    ∃ (K : RetainedCoreHistory.{u}) (B : InitialIdentification P g K.toHistory),
      A.IsPrefixOf B ∧ s < K.horizon ∧ K.eventCount = H.eventCount + 1 ∧
      K.time (Fin.last K.eventCount) = s ∧ K.stage (Fin.last K.eventCount) = Q ∧
      HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
      ∃ i : Fin K.eventCount, i.val = H.eventCount ∧
        K.stage i.castSucc = H.stage (Fin.last H.eventCount) ∧
        K.time i.castSucc = H.time (Fin.last H.eventCount) ∧
        K.stage i.succ = Q ∧ K.time i.succ = s ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        ∃ F' : Set (K.coreEvent i).incoming.terminalRegularOpen,
          HEq F' F ∧ IsCompact F' ∧
          riemannianVolumeMeasure ThreeModel (K.stage i.succ).Carrier
            (K.coreEvent i).outputMetric univ +
              ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
            riemannianVolumeMeasure ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
              (K.coreEvent i).terminal.metric F' ∧
          (∀ b : ℝ, 0 < b →
            (∀ x, InFixedHamiltonIveyRegion (K.coreEvent i).terminal.metric b x) →
            ∀ x, InFixedHamiltonIveyRegion (K.coreEvent i).outputMetric b x) ∧
          (∀ B₀ : ℝ, B₀ ≤ 0 →
            (∀ x, B₀ ≤ metricScalarAt (K.coreEvent i).terminal.metric x) →
            ∀ x, B₀ ≤ metricScalarAt (K.coreEvent i).outputMetric x) := by
  obtain ⟨K,B,hprefix,hhorizon,hcount,hend,hout,hmetric,i,hi,hP,ha,hQ,hs,hE⟩ :=
    H.exists_extension_after_metricCutCapEvent_with_source A htime E hOld hinit
  refine ⟨K,B,hprefix,hhorizon,hcount,hend,hout,hmetric,i,hi,hP,ha,hQ,hs,hE,?_⟩
  exact compact_debit_preservation_of_heq hP.symm hQ.symm ha.symm hs.symm
    (E.toRetainedCoreEvent hOld) (K.coreEvent i) hE v F hF hdebit hcurvature hscalar

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

noncomputable section

open Set
open DifferentialGeometry.Integral.Measure
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem compact_volume_debit_transport
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : RetainedCoreEvent P Q a s) (v : ℝ)
    (hdebit : ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
      riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ +
        ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F) :
    ∃ F : Set (RetainedCoreEvent.transport hP hQ ha hs E).incoming.terminalRegularOpen,
      IsCompact F ∧
      riemannianVolumeMeasure ThreeModel Q'.Carrier
          (RetainedCoreEvent.transport hP hQ ha hs E).outputMetric univ +
        ENNReal.ofReal
          ((Nat.card (RetainedCoreEvent.transport hP hQ ha hs E).transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel
        (RetainedCoreEvent.transport hP hQ ha hs E).incoming.terminalRegularOpen
        (RetainedCoreEvent.transport hP hQ ha hs E).terminal.metric F := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact hdebit

theorem RetainedCoreHistory.appendEvent_compact_volume_debit
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (v : ℝ)
    (hdebit : ∀ i : Fin H.eventCount,
      ∃ F : Set (H.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
        riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
          (H.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (H.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
        riemannianVolumeMeasure ThreeModel (H.coreEvent i).incoming.terminalRegularOpen
          (H.coreEvent i).terminal.metric F)
    (hE : ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
      riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ +
        ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F) :
    ∀ i : Fin (H.appendEvent hs E hinit).eventCount,
      ∃ F : Set ((H.appendEvent hs E hinit).coreEvent i).incoming.terminalRegularOpen,
        IsCompact F ∧
        riemannianVolumeMeasure ThreeModel ((H.appendEvent hs E hinit).stage i.succ).Carrier
          ((H.appendEvent hs E hinit).coreEvent i).outputMetric univ +
            ENNReal.ofReal
              ((Nat.card ((H.appendEvent hs E hinit).coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
        riemannianVolumeMeasure ThreeModel
          ((H.appendEvent hs E hinit).coreEvent i).incoming.terminalRegularOpen
          ((H.appendEvent hs E hinit).coreEvent i).terminal.metric F := by
  change ∀ i : Fin (H.eventCount + 1), _
  intro i
  cases i using Fin.lastCases with
  | cast i =>
    rw [H.appendEvent_coreEvent_castSucc]
    exact compact_volume_debit_transport _ _ _ _ _ v (hdebit i)
  | last =>
    rw [H.appendEvent_coreEvent_last]
    exact compact_volume_debit_transport _ _ _ _ _ v hE

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

section HistoryHorizonExtensionSource

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

variable (H : RetainedCoreHistory.{u})

theorem mem_Icc_zero_horizon_of_mem_stageDomain {k : Fin (H.eventCount + 1)} {T : ℝ}
    (hT : T ∈ H.toHistory.stageDomain k) : T ∈ Icc 0 H.horizon :=
  ⟨(H.toHistory.time_nonneg k).trans (H.toHistory.time_le_of_mem_stageDomain hT),
    (H.toHistory.le_stageEndTime_of_mem_stageDomain hT).trans
      (H.toHistory.stageEndTime_le_horizon k)⟩

theorem stageDomain_extendHorizon {T' : ℝ} (hT' : H.horizon ≤ T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (k : Fin (H.eventCount + 1)) :
    H.toHistory.stageDomain k ⊆ (H.extendHorizon T' hT' G hG).toHistory.stageDomain k := by
  intro τ hτ
  cases k using Fin.lastCases with
  | last =>
    simp only [ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc] at hτ
    unfold ObservedHistory.stageDomain
    erw [Fin.lastCases_last]
    exact ⟨hτ.1, hτ.2.trans hT'⟩
  | cast i =>
    simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] at hτ
    unfold ObservedHistory.stageDomain
    erw [Fin.lastCases_castSucc]
    exact hτ

theorem stageEndTime_extendHorizon_last {T' : ℝ} (hT' : H.horizon ≤ T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.extendHorizon T' hT' G hG).toHistory.stageEndTime (Fin.last H.eventCount) = T' := by
  unfold ObservedHistory.stageEndTime
  erw [Fin.lastCases_last]
  rfl

theorem stageEndTime_extendHorizon_castSucc {T' : ℝ} (hT' : H.horizon ≤ T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (i : Fin H.eventCount) :
    (H.extendHorizon T' hT' G hG).toHistory.stageEndTime i.castSucc =
      H.toHistory.stageEndTime i.castSucc := by
  unfold ObservedHistory.stageEndTime
  erw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  rfl

theorem activeStage_extendHorizon {T' : ℝ} (hT' : H.horizon ≤ T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (s : Icc (0 : ℝ) T') (t : Icc (0 : ℝ) H.horizon)
    (hst : (s : ℝ) = t) :
    (H.extendHorizon T' hT' G hG).toHistory.activeStage s = H.toHistory.activeStage t := by
  have hs : s = ⟨t.1, t.2.1, t.2.2.trans hT'⟩ := Subtype.ext hst
  subst hs
  rfl

theorem stageMetric_extendHorizon_last_of_mem_Icc {T' : ℝ} (hT' : H.horizon ≤ T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {τ : ℝ}
    (hτ : τ ∈ Icc (H.time (Fin.last H.eventCount)) T') :
    (H.extendHorizon T' hT' G hG).toHistory.stageMetric (Fin.last H.eventCount) τ =
      G.flow.base.metric τ := by
  unfold ObservedHistory.stageMetric
  erw [Fin.lastCases_last]
  split_ifs with hlt
  · rfl
  · have he : τ = H.time (Fin.last H.eventCount) :=
      le_antisymm (hτ.2.trans (not_lt.mp hlt)) hτ.1
    subst he
    exact hG.symm

theorem stageMetric_extendHorizon {T' : ℝ} (hT' : H.horizon ≤ T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    (j : Fin (H.eventCount + 1)) {τ : ℝ} (hτ : τ ∈ H.toHistory.stageDomain j) :
    (H.extendHorizon T' hT' G hG).toHistory.stageMetric j τ = H.toHistory.stageMetric j τ := by
  cases j using Fin.lastCases with
  | last =>
    rw [← hagree τ hτ]
    simp only [ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc] at hτ
    exact H.stageMetric_extendHorizon_last_of_mem_Icc hT' G hG ⟨hτ.1, hτ.2.trans hT'⟩
  | cast i =>
    unfold ObservedHistory.stageMetric
    erw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    rfl

theorem lt_stageEndTime_extendHorizon {T' : ℝ} (hT' : H.horizon < T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (t : Icc (0 : ℝ) H.horizon) :
    (t : ℝ) < (H.extendHorizon T' hT'.le G hG).toHistory.stageEndTime
      (H.toHistory.activeStage t) := by
  have hmem := H.toHistory.activeStage_mem t
  generalize H.toHistory.activeStage t = k at hmem ⊢
  cases k using Fin.lastCases with
  | last =>
    rw [H.stageEndTime_extendHorizon_last hT'.le G hG]
    exact t.2.2.trans_lt hT'
  | cast i =>
    rw [H.stageEndTime_extendHorizon_castSucc hT'.le G hG, H.toHistory.stageEndTime_castSucc]
    simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc, mem_Ico] at hmem
    exact hmem.2

theorem mem_Ico_extendHorizon_of_mem_stageDomain {T' : ℝ} (hT' : H.horizon < T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {k : Fin (H.eventCount + 1)} {T : ℝ}
    (hT : T ∈ H.toHistory.stageDomain k) :
    T ∈ Ico ((H.extendHorizon T' hT'.le G hG).toHistory.time k)
      ((H.extendHorizon T' hT'.le G hG).toHistory.stageEndTime k) := by
  cases k using Fin.lastCases with
  | last =>
    rw [H.stageEndTime_extendHorizon_last hT'.le G hG]
    simp only [ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc] at hT
    exact ⟨hT.1, hT.2.trans_lt hT'⟩
  | cast i =>
    rw [H.stageEndTime_extendHorizon_castSucc hT'.le G hG, H.toHistory.stageEndTime_castSucc]
    simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] at hT
    exact hT

private theorem exists_closedSlab_extension_past_right_endpoint
    {P : OrientedThreeStage.{u}} {a b : ℝ} (S : P.ClosedSlab a b) :
    ∃ (T' : ℝ) (_ : b < T') (G : P.ClosedSlab a T'),
      ∀ τ ≤ b, G.flow.base.metric τ = S.flow.base.metric τ := by
  obtain ⟨d, hbd, S', hS', heq, hjoint⟩ :=
    exists_isSolutionOn_extension_past_right_endpoint S.lt S.flow S.equation
      S.smoothUpTo.jointContMDiffOn
  obtain ⟨T', h1, h2⟩ := exists_between hbd
  have ha : a < T' := S.lt.trans h1
  let G : P.ClosedSlab a T' :=
    ⟨ha, S'.timeRestrict (Geometry.Curvature.RealTimeInterval.closed _ T' ha.le),
      isSolutionOn_timeRestrict hS' (fun _ ht => ⟨ht.1, ht.2.trans h2.le⟩)
        (fun _ ht => ⟨ht.1, ht.2.trans h2⟩),
      OrientedThreeStage.MetricSmoothUpTo.of_contMDiffOn_Ico _ S'.base.metric ha h2
        (hjoint.mono (prod_mono Ico_subset_Icc_self subset_rfl))⟩
  refine ⟨T', h1, G, fun τ hτ => ?_⟩
  change S'.base.metric τ = _
  exact heq τ hτ

theorem exists_extendHorizon_gt :
    ∃ (T' : ℝ) (_ : H.horizon < T')
      (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
      (_ : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)),
      ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
        G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ := by
  by_cases hlt : H.time (Fin.last H.eventCount) < H.horizon
  · let S := H.finalSlab hlt
    obtain ⟨T', h1, G, heq⟩ := exists_closedSlab_extension_past_right_endpoint S
    have hmet : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
        H.toHistory.stageMetric (Fin.last H.eventCount) τ = S.flow.base.metric τ := by
      intro τ _
      simp only [ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left hlt]
      rfl
    refine ⟨T', h1, G, ?_, ?_⟩
    · rw [heq _ hlt.le]
      exact H.horizon_slab_initial_metric hlt
    · intro τ hτ
      rw [hmet τ hτ]
      simp only [ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc] at hτ
      exact heq τ hτ.2
  · have hend : H.time (Fin.last H.eventCount) = H.horizon :=
      le_antisymm H.time_le_horizon (not_lt.mp hlt)
    obtain ⟨T', hT', G, hG⟩ :=
      exists_closedSlab_of_metric _ (H.initialMetric (Fin.last H.eventCount))
        (H.time (Fin.last H.eventCount))
    refine ⟨T', hend ▸ hT', G, hG, fun τ hτ => ?_⟩
    simp only [ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc] at hτ
    have he : τ = H.time (Fin.last H.eventCount) := le_antisymm (hτ.2.trans hend.ge) hτ.1
    subst he
    rw [hG]
    simp only [ObservedHistory.stageMetric, Fin.lastCases_last]
    rw [dite_eq_right hlt]

section ReducedVolume

variable {T' : ℝ} (hT' : H.horizon ≤ T')
  (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
  (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
    H.initialMetric (Fin.last H.eventCount))

theorem regularizedStageStart_extendHorizon {T : ℝ} (hT : T ≤ H.horizon) (u : ℝ)
    (j : Fin (H.eventCount + 1)) :
    (H.extendHorizon T' hT' G hG).toHistory.regularizedStageStart T u j =
      H.toHistory.regularizedStageStart T u j := by
  have hu : T - u ^ 2 ≤ T := sub_le_self _ (sq_nonneg u)
  cases j using Fin.lastCases with
  | last =>
    unfold ObservedHistory.regularizedStageStart
    rw [H.stageEndTime_extendHorizon_last hT' G hG, H.toHistory.stageEndTime_last,
      min_eq_left (hu.trans (hT.trans hT')), min_eq_left (hu.trans hT)]
  | cast i =>
    unfold ObservedHistory.regularizedStageStart
    rw [H.stageEndTime_extendHorizon_castSucc hT' G hG]

theorem stageRegularizedExtendedAction_extendHorizon
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    {T : ℝ} (hT : T ≤ H.horizon) (B u v : ℝ) (j : Fin (H.eventCount + 1))
    (α : ℝ → (H.stage j).Carrier) :
    (H.extendHorizon T' hT' G hG).toHistory.stageRegularizedExtendedAction j T B α
        ((H.extendHorizon T' hT' G hG).toHistory.regularizedStageStart T u j)
        ((H.extendHorizon T' hT' G hG).toHistory.regularizedStageEnd T v j) =
      H.toHistory.stageRegularizedExtendedAction j T B α
        (H.toHistory.regularizedStageStart T u j) (H.toHistory.regularizedStageEnd T v j) := by
  rw [H.regularizedStageStart_extendHorizon hT' G hG hT]
  unfold ObservedHistory.stageRegularizedExtendedAction
  apply DifferentialGeometry.Analysis.lowerBoundedIntegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  unfold ObservedHistory.stageRegularizedLagrangian
  rw [H.stageMetric_extendHorizon hT' G hG hagree j
    (H.toHistory.mapsTo_regularizedStage_Ioo T u v j ht)]
  rfl

theorem regularizedExtendedAction_extendHorizon
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    (first last : Fin (H.eventCount + 1)) {T : ℝ} (hT : T ≤ H.horizon) (B u v : ℝ)
    (α : (j : H.toHistory.StageInterval first last) → ℝ → (H.stage j.val).Carrier) :
    (H.extendHorizon T' hT' G hG).toHistory.regularizedExtendedAction first last T B u v α =
      H.toHistory.regularizedExtendedAction first last T B u v α :=
  Finset.sum_congr rfl fun j _ =>
    H.stageRegularizedExtendedAction_extendHorizon hT' G hG hagree hT B u v j.val (α j)

theorem regularizedActionValues_extendHorizon
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {T : ℝ} (hT : T ≤ H.horizon)
    (B u v : ℝ) (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    (H.extendHorizon T' hT' G hG).toHistory.regularizedActionValues first last hle T B u v p q =
      H.toHistory.regularizedActionValues first last hle T B u v p q := by
  have hu : T - u ^ 2 ≤ T := sub_le_self _ (sq_nonneg u)
  have hv : T - v ^ 2 ≤ T := sub_le_self _ (sq_nonneg v)
  have hupper : T - u ^ 2 ∈ Icc ((H.extendHorizon T' hT' G hG).toHistory.time last)
      ((H.extendHorizon T' hT' G hG).toHistory.stageEndTime last) ↔
      T - u ^ 2 ∈ Icc (H.toHistory.time last) (H.toHistory.stageEndTime last) := by
    cases last using Fin.lastCases with
    | last =>
      rw [H.stageEndTime_extendHorizon_last hT' G hG, H.toHistory.stageEndTime_last]
      exact ⟨fun h => ⟨h.1, hu.trans hT⟩, fun h => ⟨h.1, hu.trans (hT.trans hT')⟩⟩
    | cast i =>
      rw [H.stageEndTime_extendHorizon_castSucc hT' G hG]
      rfl
  have hlower : T - v ^ 2 ∈ (H.extendHorizon T' hT' G hG).toHistory.stageDomain first ↔
      T - v ^ 2 ∈ H.toHistory.stageDomain first := by
    refine ⟨fun h => ?_, fun h => H.stageDomain_extendHorizon hT' G hG first h⟩
    cases first using Fin.lastCases with
    | last =>
      unfold ObservedHistory.stageDomain at h
      erw [Fin.lastCases_last] at h
      simp only [ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc]
      exact ⟨h.1, hv.trans hT⟩
    | cast i =>
      unfold ObservedHistory.stageDomain at h
      erw [Fin.lastCases_castSucc] at h
      simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc]
      exact h
  ext A
  constructor
  · rintro ⟨h1, h2, h3, h4, α, hα, hp, hq, hcross, hA⟩
    refine ⟨h1, h2, hupper.mp h3, hlower.mp h4, α, fun j => ?_, hp, hq, hcross, ?_⟩
    · exact H.regularizedStageStart_extendHorizon hT' G hG hT u j.val ▸ hα j
    · exact (H.regularizedExtendedAction_extendHorizon hT' G hG hagree first last hT B u v
        α).symm.trans hA
  · rintro ⟨h1, h2, h3, h4, α, hα, hp, hq, hcross, hA⟩
    refine ⟨h1, h2, hupper.mpr h3, hlower.mpr h4, α, fun j => ?_, hp, hq, hcross, ?_⟩
    · exact (H.regularizedStageStart_extendHorizon hT' G hG hT u j.val).symm ▸ hα j
    · exact (H.regularizedExtendedAction_extendHorizon hT' G hG hagree first last hT B u v
        α).trans hA

theorem regularizedCost_extendHorizon
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {T : ℝ} (hT : T ≤ H.horizon)
    (B u v : ℝ) (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    (H.extendHorizon T' hT' G hG).toHistory.regularizedCost first last hle T B u v p q =
      H.toHistory.regularizedCost first last hle T B u v p q := by
  unfold ObservedHistory.regularizedCost
  rw [H.regularizedActionValues_extendHorizon hT' G hG hagree first last hle hT]

theorem regularizedDensity_extendHorizon
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {T : ℝ} (hT : T ≤ H.horizon)
    (B v : ℝ) (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    (H.extendHorizon T' hT' G hG).toHistory.regularizedDensity first last hle T B v p q =
      H.toHistory.regularizedDensity first last hle T B v p q := by
  unfold ObservedHistory.regularizedDensity
  rw [H.regularizedActionValues_extendHorizon hT' G hG hagree first last hle hT]

theorem regularMinimizerEndpoints_extendHorizon
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {T : ℝ} (hT : T ≤ H.horizon)
    (B v : ℝ) (p : (H.stage last).Carrier) :
    (H.extendHorizon T' hT' G hG).toHistory.regularMinimizerEndpoints first last hle T B v p =
      H.toHistory.regularMinimizerEndpoints first last hle T B v p := by
  ext q
  constructor
  · rintro ⟨α, hα, hp, hq, hcross, hA⟩
    refine ⟨α, fun j => ?_, hp, hq, hcross, ?_⟩
    · exact H.regularizedStageStart_extendHorizon hT' G hG hT 0 j.val ▸ hα j
    · exact (H.regularizedExtendedAction_extendHorizon hT' G hG hagree first last hT B 0 v
        α).symm.trans (hA.trans
          (H.regularizedCost_extendHorizon hT' G hG hagree first last hle hT B 0 v p q))
  · rintro ⟨α, hα, hp, hq, hcross, hA⟩
    refine ⟨α, fun j => ?_, hp, hq, hcross, ?_⟩
    · exact (H.regularizedStageStart_extendHorizon hT' G hG hT 0 j.val).symm ▸ hα j
    · exact (H.regularizedExtendedAction_extendHorizon hT' G hG hagree first last hT B 0 v
        α).trans (hA.trans
          (H.regularizedCost_extendHorizon hT' G hG hagree first last hle hT B 0 v p q).symm)

private theorem regularizedDensity_eq_zero_of_not_mem_stageDomain
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {T v : ℝ}
    (hdom : T - v ^ 2 ∉ H.toHistory.stageDomain first) (B : ℝ) (p : (H.stage last).Carrier)
    (q : (H.stage first).Carrier) :
    H.toHistory.regularizedDensity first last hle T B v p q = 0 :=
  nonpos_iff_eq_zero.mp (iSup₂_le fun _ hA => absurd hA.2.2.2.1 hdom)

end ReducedVolume

private theorem reducedVolume_eq_limsup (K : RetainedCoreHistory.{u})
    (k : Fin (K.eventCount + 1)) (p : (K.stage k).Carrier) (T v : ℝ)
    (first : Fin (K.eventCount + 1))
    (hfirst : K.toHistory.activeStage (projIcc 0 K.horizon K.horizon_nonneg (T - v ^ 2)) = first)
    (hle : first ≤ k) :
    K.reducedVolume k p T v =
      Filter.limsup (fun B : ℝ =>
        ∫⁻ q in K.toHistory.regularMinimizerEndpoints first k hle T B v p,
          K.toHistory.regularizedDensity first k hle T B v p q
          ∂Integral.Measure.riemannianVolumeMeasure ThreeModel (K.stage first).Carrier
            (K.toHistory.stageMetric first (T - v ^ 2))) Filter.atTop := by
  subst hfirst
  exact dite_eq_left hle

private theorem reducedVolume_eq_zero (K : RetainedCoreHistory.{u})
    (k : Fin (K.eventCount + 1)) (p : (K.stage k).Carrier) (T v : ℝ)
    (first : Fin (K.eventCount + 1))
    (hfirst : K.toHistory.activeStage (projIcc 0 K.horizon K.horizon_nonneg (T - v ^ 2)) = first)
    (hle : ¬ first ≤ k) : K.reducedVolume k p T v = 0 := by
  subst hfirst
  exact dite_eq_right hle

theorem reducedVolume_extendHorizon {T' : ℝ} (hT' : H.horizon ≤ T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    (k : Fin (H.eventCount + 1)) (p : (H.stage k).Carrier) {T v : ℝ} (hT : T ≤ H.horizon) :
    (H.extendHorizon T' hT' G hG).reducedVolume k p T v = H.reducedVolume k p T v := by
  have hlow : T - v ^ 2 ≤ H.horizon := (sub_le_self _ (sq_nonneg v)).trans hT
  set first := H.toHistory.activeStage (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2))
  have hfirst : (H.extendHorizon T' hT' G hG).toHistory.activeStage
      (projIcc 0 (H.extendHorizon T' hT' G hG).horizon
        (H.extendHorizon T' hT' G hG).horizon_nonneg (T - v ^ 2)) = first := by
    apply H.activeStage_extendHorizon hT' G hG
    change max 0 (min T' (T - v ^ 2)) = max 0 (min H.horizon (T - v ^ 2))
    rw [min_eq_right (hlow.trans hT'), min_eq_right hlow]
  by_cases hle : first ≤ k
  · rw [reducedVolume_eq_limsup (H.extendHorizon T' hT' G hG) k p T v first hfirst hle,
      reducedVolume_eq_limsup H k p T v first rfl hle]
    refine congrArg (fun f : ℝ → ENNReal => Filter.limsup f Filter.atTop) (funext fun B => ?_)
    rw [H.regularMinimizerEndpoints_extendHorizon hT' G hG hagree first k hle hT B v p]
    erw [funext (H.regularizedDensity_extendHorizon hT' G hG hagree first k hle hT B v p)]
    by_cases hdom : T - v ^ 2 ∈ H.toHistory.stageDomain first
    · rw [H.stageMetric_extendHorizon hT' G hG hagree first hdom]
      rfl
    · erw [funext (H.regularizedDensity_eq_zero_of_not_mem_stageDomain first k hle hdom B p)]
      exact lintegral_zero.trans lintegral_zero.symm
  · rw [reducedVolume_eq_zero (H.extendHorizon T' hT' G hG) k p T v first hfirst hle,
      reducedVolume_eq_zero H k p T v first rfl hle]

theorem isParabolicallyRmControlledBall_extendHorizon {T' : ℝ} (hT' : H.horizon ≤ T')
    (G : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      G.flow.base.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    (t : Icc (0 : ℝ) H.horizon) (p : (H.toHistory.stageAt t).Carrier) (r : ℝ)
    (hball : H.toHistory.isParabolicallyRmControlledBall t p r) :
    (H.extendHorizon T' hT' G hG).toHistory.isParabolicallyRmControlledBall
      ⟨t.1, t.2.1, t.2.2.trans hT'⟩ p r := by
  obtain ⟨hr, a, hat, ha, htrace⟩ := hball
  refine ⟨hr, ⟨a.1, a.2.1, a.2.2.trans hT'⟩, hat, ha, fun x hx => ?_⟩
  have hmt : (H.extendHorizon T' hT' G hG).toHistory.stageMetric
      ((H.extendHorizon T' hT' G hG).toHistory.activeStage ⟨t.1, t.2.1, t.2.2.trans hT'⟩) t =
      H.toHistory.stageMetric (H.toHistory.activeStage t) t :=
    H.stageMetric_extendHorizon hT' G hG hagree _ (H.toHistory.activeStage_mem t)
  rw [hmt] at hx
  obtain ⟨A, hA1, hA2⟩ := htrace x hx
  refine ⟨⟨A.point, A.endpoint_eq, A.crossing⟩, fun s has hst => ?_, hA2⟩
  let s₀ : Icc (0 : ℝ) H.horizon := ⟨s.1, s.2.1, (show (s : ℝ) ≤ t from hst).trans t.2.2⟩
  have hms : (H.extendHorizon T' hT' G hG).toHistory.stageMetric
      ((H.extendHorizon T' hT' G hG).toHistory.activeStage s) s =
      H.toHistory.stageMetric (H.toHistory.activeStage s₀) s₀ :=
    H.stageMetric_extendHorizon hT' G hG hagree _ (H.toHistory.activeStage_mem s₀)
  rw [hms]
  exact hA1 s₀ has hst

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
end
end HistoryHorizonExtensionSource

section BasicSource

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem regularCrossing_iff_of_samePresentation
    {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    {E F : MetricCutCapEvent P Q a s} (R : E.SamePresentation F)
    (p : P.Carrier) (q : Q.Carrier) : E.RegularCrossing p q ↔ F.RegularCrossing p q := by
  cases E
  cases F
  cases R.discarded_eq
  cases R.capped_eq
  cases eq_of_heq R.transition_heq
  cases eq_of_heq R.old_heq
  cases eq_of_heq R.oldCharts_heq
  cases eq_of_heq R.oldOutput_heq
  rfl

private theorem curvature_normSq_eq_of_open_eq
    {P : OrientedThreeStage.{u}} {U V : TopologicalSpace.Opens P.Carrier}
    (hUV : U = V) (gU : SmoothRiemannianMetric ThreeModel U)
    (gV : SmoothRiemannianMetric ThreeModel V) (hg : HEq gU gV)
    (p : P.Carrier) (hpU : p ∈ U) (hpV : p ∈ V) :
    normSq0S gU ⟨p, hpU⟩ 4 (metricRm04At gU ⟨p, hpU⟩) =
      normSq0S gV ⟨p, hpV⟩ 4 (metricRm04At gV ⟨p, hpV⟩) := by
  cases hUV
  cases eq_of_heq hg
  rfl

theorem terminal_curvature_normSq_eq_of_samePresentation
    {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    {E F : MetricCutCapEvent P Q a s} (R : E.SamePresentation F)
    (p : P.Carrier) (hpE : p ∈ E.incoming.terminalRegularOpen)
    (hpF : p ∈ F.incoming.terminalRegularOpen) :
    normSq0S E.terminal.metric ⟨p, hpE⟩ 4
        (metricRm04At E.terminal.metric ⟨p, hpE⟩) =
      normSq0S F.terminal.metric ⟨p, hpF⟩ 4
        (metricRm04At F.terminal.metric ⟨p, hpF⟩) :=
  curvature_normSq_eq_of_open_eq (eq_of_heq R.terminalRegion_heq)
    E.terminal.metric F.terminal.metric R.terminalMetric_heq p hpE hpF

theorem noncollapsedBefore_of_samePresentation
    {H K : RetainedCoreHistory.{u}} (R : H.toHistory.SamePresentation K.toHistory)
    {κ ρ t₀ : ℝ} (hnc : H.NoncollapsedBefore κ ρ t₀) :
    K.NoncollapsedBefore κ ρ t₀ := by
  rcases H with ⟨T, hT, n, times, htimes, hzero, hlast, stages, initialH,
    eventsH, hinitialH, houtputH, finalH, hfinalH⟩
  rcases K with ⟨T', hT', n', times', htimes', hzero', hlast', stages', initialK,
    eventsK, hinitialK, houtputK, finalK, hfinalK⟩
  have hhorizon : T = T' := R.horizon_eq
  subst T'
  have hcount : n = n' := R.count_eq
  subst n'
  have htime : times = times' := funext fun j => R.time_eq j
  subst times'
  have hstage : stages = stages' := funext fun j => R.stage_eq j
  subst stages'
  let LH : RetainedCoreHistory.{u} :=
    ⟨T, hT, n, times, htimes, hzero, hlast, stages, initialH,
      eventsH, hinitialH, houtputH, finalH, hfinalH⟩
  let KH : RetainedCoreHistory.{u} :=
    ⟨T, hT', n, times, htimes', hzero', hlast', stages, initialK,
      eventsK, hinitialK, houtputK, finalK, hfinalK⟩
  let L := LH.toHistory
  let K := KH.toHistory
  change L.SamePresentation K at R
  change LH.NoncollapsedBefore κ ρ t₀ at hnc
  change KH.NoncollapsedBefore κ ρ t₀
  have hmetric (j : Fin (n + 1)) (v : ℝ) (hv : v ∈ L.stageDomain j) :
      L.stageMetric j v = K.stageMetric j v :=
    eq_of_heq (R.metric_heq j v hv)
  intro t p r ht hr hball
  have hballL : L.isParabolicallyRmControlledBall t p r := by
    obtain ⟨hrpos, a, hat, ha, htraces⟩ := hball
    refine ⟨hrpos, a, hat, ha, ?_⟩
    intro x hx
    have hxK : x ∈ riemannianBallOf (K.stageMetric (K.activeStage t) t) p r := by
      change x ∈ riemannianBallOf (K.stageMetric (L.activeStage t) t) p r
      rw [← hmetric (L.activeStage t) t (L.activeStage_mem t)]
      exact hx
    obtain ⟨A, hA⟩ := htraces x hxK
    let B : BackwardPointTrace L (L.activeStage a) (L.activeStage t)
        (L.activeStage_mono hat) x :=
      { point := fun j hf hl => A.point j hf hl
        endpoint_eq := A.endpoint_eq
        crossing := fun i hf hl =>
          (regularCrossing_iff_of_samePresentation (R.event_eq i) _ _).mpr (A.crossing i hf hl) }
    refine ⟨B, ?_, ?_⟩
    · intro s has hst
      change r ^ 4 * normSq0S (L.stageMetric (L.activeStage s) s)
        (A.point (L.activeStage s) (L.activeStage_mono has) (L.activeStage_mono hst)) 4
        (metricRm04At (L.stageMetric (L.activeStage s) s)
          (A.point (L.activeStage s) (L.activeStage_mono has) (L.activeStage_mono hst))) ≤ 1
      rw [hmetric (L.activeStage s) s (L.activeStage_mem s)]
      exact hA.1 s has hst
    · intro i hf hl
      let yL : (L.event i).incoming.terminalRegularOpen :=
        ⟨B.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl),
          (B.crossing i hf hl).mem_terminalRegularRegion (L.event i)⟩
      let yK : (K.event i).incoming.terminalRegularOpen :=
        ⟨A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl),
          (A.crossing i hf hl).mem_terminalRegularRegion (K.event i)⟩
      have hnorm : normSq0S (L.event i).terminal.metric yL 4
          (metricRm04At (L.event i).terminal.metric yL) =
          normSq0S (K.event i).terminal.metric yK 4
            (metricRm04At (K.event i).terminal.metric yK) :=
        terminal_curvature_normSq_eq_of_samePresentation (R.event_eq i)
          (A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) yL.property yK.property
      change r ^ 4 * normSq0S (L.event i).terminal.metric yL 4
        (metricRm04At (L.event i).terminal.metric yL) ≤ 1
      rw [hnorm]
      exact hA.2 i hf hl
  have hvolume := hnc t p r ht hr hballL
  rw [hmetric (L.activeStage t) t (L.activeStage_mem t)] at hvolume
  exact hvolume

namespace RetainedCoreHistory

theorem noncollapsedBefore_iff_of_samePresentation
    {H K : RetainedCoreHistory.{u}} (R : H.toHistory.SamePresentation K.toHistory)
    (κ ρ t₀ : ℝ) : H.NoncollapsedBefore κ ρ t₀ ↔ K.NoncollapsedBefore κ ρ t₀ :=
  ⟨noncollapsedBefore_of_samePresentation R, noncollapsedBefore_of_samePresentation R.symm⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end BasicSource

section FiniteHorizonContinuationSource

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem prefix_initial_stage {H K : ObservedHistory.{u}} (h : H.IsPrefixOf K) :
    K.stage 0 = H.stage 0 := by
  have hh := h.presentation.stage_eq 0
  simpa only [Fin.cast_zero, ObservedHistory.restrict_stage_zero] using hh

theorem initialMetric_heq_of_isPrefixOf {H K : ObservedHistory.{u}} (h : H.IsPrefixOf K) :
    HEq (K.initialMetric 0) (H.initialMetric 0) := by
  have hh := h.presentation.initialMetric_heq 0
  simpa only [Fin.cast_zero, ObservedHistory.restrict_initialMetric_zero, ObservedHistory.restrict_stage_zero] using hh

theorem initial_card_add_volume_eq_of_isPrefixOf {H K : ObservedHistory.{u}} (h : H.IsPrefixOf K)
    (v C B : ℝ) :
    (Nat.card (ConnectedComponents (K.stage 0).Carrier) : ℝ) +
        2 * (Real.exp (C * B) *
          (riemannianVolumeMeasure ThreeModel (K.stage 0).Carrier
            (K.initialMetric 0) univ).toReal / v) =
      Nat.card (ConnectedComponents (H.stage 0).Carrier) +
        2 * (Real.exp (C * B) *
          (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
            (H.initialMetric 0) univ).toReal / v) := by
  let f := fun q : Sigma fun P : OrientedThreeStage.{u} => P.Metric =>
    (Nat.card (ConnectedComponents q.1.Carrier) : ℝ) +
      2 * (Real.exp (C * B) *
        (riemannianVolumeMeasure ThreeModel q.1.Carrier q.2 univ).toReal / v)
  have hpair : (⟨K.stage 0, K.initialMetric 0⟩ : Sigma fun P : OrientedThreeStage.{u} => P.Metric) =
      ⟨H.stage 0, H.initialMetric 0⟩ :=
    Sigma.ext (prefix_initial_stage h) (initialMetric_heq_of_isPrefixOf h)
  change f ⟨K.stage 0, K.initialMetric 0⟩ = f ⟨H.stage 0, H.initialMetric 0⟩
  exact congrArg f hpair

theorem RetainedCoreHistory.exists_closedSlab_extension_to_horizon_of_volume_debit
    (H : RetainedCoreHistory.{u})
    (S : Set (RetainedCoreHistory.{u})) (hH : H ∈ S)
    {B C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (hprefix : ∀ K ∈ S, H.toHistory.IsPrefixOf K.toHistory)
    (hhorizon : ∀ K ∈ S, K.horizon ≤ B)
    (hend : ∀ K ∈ S, K.time (Fin.last K.eventCount) = K.horizon)
    (hscalar : ∀ K ∈ S, ∀ i : Fin K.eventCount,
      ∀ t ∈ Ico (K.time i.castSucc) (K.time i.succ),
      ∀ x : (K.stage i.castSucc).Carrier,
        -C ≤ metricScalarAt ((K.coreEvent i).incoming.flow.base.metric t) x)
    (hdebit : ∀ K ∈ S, ∀ i : Fin K.eventCount,
      ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
        riemannianVolumeMeasure ThreeModel (K.stage i.succ).Carrier
          (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
        riemannianVolumeMeasure ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
          (K.coreEvent i).terminal.metric F)
    (hproduce : ∀ K ∈ S, K.horizon < B →
      ∀ (s : ℝ) (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s),
      s ≤ B →
      G.flow.base.metric (K.time (Fin.last K.eventCount)) =
        K.initialMetric (Fin.last K.eventCount) → G.SingularEndpoint →
      ∃ (Q : OrientedThreeStage.{u})
        (E : RetainedCoreEvent (K.stage (Fin.last K.eventCount)) Q
          (K.time (Fin.last K.eventCount)) s)
        (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric
          (K.time (Fin.last K.eventCount)) = K.initialMetric (Fin.last K.eventCount)),
        E.incoming = G ∧ K.appendEvent E.incoming.lt E hinit ∈ S) :
    ∃ J ∈ S, J.horizon = B ∨
      ∃ (hB : J.horizon ≤ B)
        (G : (J.stage (Fin.last J.eventCount)).ClosedSlab
          (J.time (Fin.last J.eventCount)) B)
        (hG : G.flow.base.metric (J.time (Fin.last J.eventCount)) =
          J.initialMetric (Fin.last J.eventCount)),
        H.toHistory.IsPrefixOf (J.extendHorizon B hB G hG).toHistory := by
  classical
  let budget : ℝ := Nat.card (ConnectedComponents (H.stage 0).Carrier) +
    2 * (Real.exp (C * B) *
      (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
        (H.initialMetric 0) univ).toReal / v)
  have hbound : ∀ K ∈ S, (K.eventCount : ℝ) ≤ budget := by
    intro K hK
    have h := K.toHistory.eventCount_le_card_initial_add_volume_bound hv hC
      (hhorizon K hK) (hscalar K hK) (hdebit K hK)
    rw [initial_card_add_volume_eq_of_isPrefixOf (hprefix K hK) v C B] at h
    exact h
  have hfinite : (RetainedCoreHistory.eventCount '' S).Finite := by
    apply (Set.finite_Iic ⌈budget⌉₊).subset
    rintro n ⟨K, hK, rfl⟩
    exact_mod_cast (hbound K hK).trans (Nat.le_ceil budget)
  obtain ⟨n, hn, hmax⟩ := Set.exists_max_image
    (RetainedCoreHistory.eventCount '' S) id hfinite ⟨H.eventCount, H, hH, rfl⟩
  obtain ⟨K, hK, rfl⟩ := hn
  have hmaxK : ∀ L ∈ S, L.eventCount ≤ K.eventCount :=
    fun L hL => hmax _ ⟨L, hL, rfl⟩
  rcases eq_or_lt_of_le (hhorizon K hK) with heq | hlt
  · exact ⟨K, hK, Or.inl heq⟩
  obtain ⟨G, hinit⟩ | ⟨s, G, hs, hinit, hsing⟩ :=
    (K.stage (Fin.last K.eventCount)).exists_closedSlab_or_singular_incomingSlab_from_time
      (K.initialMetric (Fin.last K.eventCount)) ((hend K hK).trans_lt hlt)
  · refine ⟨K, hK, Or.inr ⟨hlt.le, G, hinit, ?_⟩⟩
    exact (hprefix K hK).trans (K.extendHorizon_isPrefixOf_of_time_eq_horizon
      B hlt.le G hinit (hend K hK))
  · obtain ⟨Q, E, hE, _, hmem⟩ := hproduce K hK hlt s G hs hinit hsing
    have hcount := hmaxK (K.appendEvent E.incoming.lt E hE) hmem
    change K.eventCount + 1 ≤ K.eventCount at hcount
    omega

theorem RetainedCoreHistory.exists_extension_to_horizon_of_volume_debit
    {P : OrientedThreeStage.{u}} {g : P.Metric} (H : RetainedCoreHistory.{u})
    (A : InitialIdentification P g H.toHistory)
    (S : Set (RetainedCoreHistory.{u})) (hH : H ∈ S)
    {B C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (hprefix : ∀ K ∈ S, H.toHistory.IsPrefixOf K.toHistory)
    (hhorizon : ∀ K ∈ S, K.horizon ≤ B)
    (hend : ∀ K ∈ S, K.time (Fin.last K.eventCount) = K.horizon)
    (hscalar : ∀ K ∈ S, ∀ i : Fin K.eventCount,
      ∀ t ∈ Ico (K.time i.castSucc) (K.time i.succ),
      ∀ x : (K.stage i.castSucc).Carrier,
        -C ≤ metricScalarAt ((K.coreEvent i).incoming.flow.base.metric t) x)
    (hdebit : ∀ K ∈ S, ∀ i : Fin K.eventCount,
      ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
        riemannianVolumeMeasure ThreeModel (K.stage i.succ).Carrier
          (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
        riemannianVolumeMeasure ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
          (K.coreEvent i).terminal.metric F)
    (hproduce : ∀ K ∈ S, K.horizon < B →
      ∀ (s : ℝ) (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s),
      s ≤ B →
      G.flow.base.metric (K.time (Fin.last K.eventCount)) =
        K.initialMetric (Fin.last K.eventCount) → G.SingularEndpoint →
      ∃ (Q : OrientedThreeStage.{u})
        (E : RetainedCoreEvent (K.stage (Fin.last K.eventCount)) Q
          (K.time (Fin.last K.eventCount)) s)
        (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric
          (K.time (Fin.last K.eventCount)) = K.initialMetric (Fin.last K.eventCount)),
        E.incoming = G ∧ K.appendEvent E.incoming.lt E hinit ∈ S) :
    ∃ (K : RetainedCoreHistory.{u}) (A' : InitialIdentification P g K.toHistory),
      K.horizon = B ∧ A.IsPrefixOf A' ∧
      ∃ J ∈ S, J.toHistory.IsPrefixOf K.toHistory ∧ K.eventCount = J.eventCount := by
  classical
  obtain ⟨J, hJ, hJB | ⟨hB, G, hG, hp⟩⟩ :=
    H.exists_closedSlab_extension_to_horizon_of_volume_debit S hH hC hv hprefix hhorizon
      hend hscalar hdebit hproduce
  · let A' := A.ofStageZero (prefix_initial_stage (hprefix J hJ))
      (initialMetric_heq_of_isPrefixOf (hprefix J hJ))
    refine ⟨J, A', hJB, ⟨hprefix J hJ, ?_⟩,
      J, hJ, ObservedHistory.IsPrefixOf.refl _, rfl⟩
    exact (A.map_of_stageZero_heq _ _).symm
  · let K := J.extendHorizon B hB G hG
    let A' := A.ofStageZero (prefix_initial_stage hp) (initialMetric_heq_of_isPrefixOf hp)
    exact ⟨K, A', rfl, ⟨hp, (A.map_of_stageZero_heq _ _).symm⟩,
      J, hJ, J.extendHorizon_isPrefixOf_of_time_eq_horizon B hB G hG (hend J hJ), rfl⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end FiniteHorizonContinuationSource

section ControlledRestartSource

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem exists_closedSlab_control_time_zero (P : OrientedThreeStage.{u})
    (g : P.Metric) (K : ℝ)
    (hK : ∀ x : P.Carrier, Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K) :
    ∃ G : P.ClosedSlab 0 (compactCurvatureControlTime 3 K),
      G.flow.base.metric 0 = g ∧
      ∀ t ∈ Icc 0 (compactCurvatureControlTime 3 K), ∀ x : P.Carrier,
        Real.sqrt (normSq0S (G.flow.base.metric t) x 4 (metricRm04 (G.flow.base.metric t) x)) ≤
          Real.sqrt (2 * K ^ 2 + 1) := by
  obtain ⟨τ, hτ, ⟨F⟩⟩ := exists_compact_flow_beyond_control_time g (by simp : Module.finrank ℝ ThreeSpace = 3) K hK
  have hT : 0 < compactCurvatureControlTime 3 K := compactCurvatureControlTime_pos 3 K
  have hτ' : compactCurvatureControlTime 3 K < τ := by simpa only [finrank_euclideanSpace_fin] using hτ
  have hjoint := metricCLMSection_jointContMDiffOn_of_chartGram_on
    F.S.family.metric (Ico 0 τ) F.joint
  let G := OrientedThreeStage.ClosedSlab.ofClosedOpen P F.time_pos F.S F.isSolution hjoint hT hτ'
  refine ⟨G, F.start, ?_⟩
  have hsub : Icc 0 (compactCurvatureControlTime 3 K) ⊆ (RealTimeInterval.closedOpen 0 τ F.time_pos).carrier :=
    fun t ht => ⟨ht.1, ht.2.trans_lt hτ'⟩
  exact curvature_bound_from_initial_compact (compactCurvatureControlTime 3 K) hT.le K
    (by simp) _ F.S F.isSolution hsub
    (fun t ht => ⟨ht.1, ht.2.trans hτ'⟩)
    (fun x i j => (F.joint x i j).mono (Set.prod_mono hsub subset_rfl))
    (fun x => by
      have hstart : F.S.base.metric 0 = g := F.start
      rw [hstart]
      exact hK x)

theorem exists_closedSlab_of_curvature_bound (P : OrientedThreeStage.{u})
    (g : P.Metric) (K : ℝ)
    (hK : ∀ x : P.Carrier, Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ K) (a : ℝ) :
    ∃ G : P.ClosedSlab a (a + compactCurvatureControlTime 3 K),
      G.flow.base.metric a = g ∧
      ∀ t ∈ Icc a (a + compactCurvatureControlTime 3 K), ∀ x : P.Carrier,
        Real.sqrt (normSq0S (G.flow.base.metric t) x 4 (metricRm04 (G.flow.base.metric t) x)) ≤
          Real.sqrt (2 * K ^ 2 + 1) := by
  obtain ⟨G, hG, hbound⟩ := exists_closedSlab_control_time_zero P g K hK
  have h : ∃ H : P.ClosedSlab (0 + a) (compactCurvatureControlTime 3 K + a),
      H.flow.base.metric a = g ∧
      ∀ t ∈ Icc a (a + compactCurvatureControlTime 3 K), ∀ x : P.Carrier,
        Real.sqrt (normSq0S (H.flow.base.metric t) x 4 (metricRm04 (H.flow.base.metric t) x)) ≤
          Real.sqrt (2 * K ^ 2 + 1) := by
    refine ⟨G.timeTranslate a, ?_, ?_⟩
    · rw [OrientedThreeStage.ClosedSlab.timeTranslate_metric, sub_self]
      exact hG
    · intro t ht x
      rw [OrientedThreeStage.ClosedSlab.timeTranslate_metric]
      exact hbound (t - a) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩ x
  rw [zero_add, add_comm (compactCurvatureControlTime 3 K) a] at h
  exact h

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

theorem exists_closedSlab_restart_of_curvature_bound (E : MetricCutCapEvent P Q a s)
    (K : ℝ) (hK : ∀ x : Q.Carrier,
      Real.sqrt (normSq0S E.outputMetric x 4 (metricRm04 E.outputMetric x)) ≤ K) :
    ∃ G : Q.ClosedSlab s (s + compactCurvatureControlTime 3 K),
      G.flow.base.metric s = E.outputMetric ∧
      ∀ t ∈ Icc s (s + compactCurvatureControlTime 3 K), ∀ x : Q.Carrier,
        Real.sqrt (normSq0S (G.flow.base.metric t) x 4 (metricRm04 (G.flow.base.metric t) x)) ≤
          Real.sqrt (2 * K ^ 2 + 1) :=
  exists_closedSlab_of_curvature_bound Q E.outputMetric K hK s

end MetricCutCapEvent

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold ThreeModel M]

theorem exists_compact_flow_of_normalized_scalar_bound_of_fixedHamiltonIveyRegion
    (g : SmoothRiemannianMetric ThreeModel M) {A a Q b : ℝ}
    (hA : 0 < A) (hQ : 0 < Q) (ha : A ≤ a * Q)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion g a x)
    (hscalar : ∀ x, metricScalarAt g x ≤ b * Q) :
    let K := 2 * Real.sqrt 3 * (max b 0 / 2 + max b (Real.exp 4 / A))
    ∃ T : ℝ, compactCurvatureControlTime 3 K / Q < T ∧
      ∃ F : FlowTo g T,
        ∀ t ∈ Icc 0 (compactCurvatureControlTime 3 K / Q), ∀ x : M,
          Real.sqrt (normSq0S (F.S.base.metric t) x 4 (metricRm04 (F.S.base.metric t) x)) ≤
            Real.sqrt (2 * K ^ 2 + 1) * Q := by
  apply exists_compact_flow_scaled_curvature_bound g (by simp [ThreeSpace]) _ hQ
  intro x
  have h := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion g x (div_pos hA hQ)
    ((div_le_iff₀ hQ).mpr ha) (hfixed x) (hscalar x)
  have he : Real.exp 4 / (A / Q) = (Real.exp 4 / A) * Q := by field_simp
  have hm : max (b * Q) 0 = max b 0 * Q := by
    rw [max_mul_of_nonneg _ _ hQ.le, zero_mul]
  rw [he, hm, ← max_mul_of_nonneg _ _ hQ.le] at h
  convert! h using 1
  ring

omit [CompactSpace M] in
theorem exists_uniform_compact_flow_of_normalized_scalar_bound_of_fixedHamiltonIveyRegion
    {A : ℝ} (hA : 0 < A) (b : ℝ) :
    ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        [BoundarylessManifold ThreeModel X],
        ∀ (g : SmoothRiemannianMetric ThreeModel X) (a Q : ℝ),
          0 < Q → A ≤ a * Q →
          (∀ x, InFixedHamiltonIveyRegion g a x) →
          (∀ x, metricScalarAt g x ≤ b * Q) →
          ∃ T : ℝ, τ / Q < T ∧ ∃ F : FlowTo g T,
            ∀ t ∈ Icc 0 (τ / Q), ∀ x : X,
              Real.sqrt (normSq0S (F.S.base.metric t) x 4 (metricRm04 (F.S.base.metric t) x)) ≤
                C * Q := by
  let K := 2 * Real.sqrt 3 * (max b 0 / 2 + max b (Real.exp 4 / A))
  refine ⟨compactCurvatureControlTime 3 K, Real.sqrt (2 * K ^ 2 + 1),
    compactCurvatureControlTime_pos 3 K, ?_, ?_⟩
  · apply Real.sqrt_pos.mpr
    nlinarith [sq_nonneg K]
  · intro X _ _ _ _ _ _ g a Q hQ ha hfixed hscalar
    exact exists_compact_flow_of_normalized_scalar_bound_of_fixedHamiltonIveyRegion
      g hA hQ ha hfixed hscalar

theorem MetricCutCapEvent.exists_closedSlab_restart_of_normalized_scalar_bound_of_fixedHamiltonIveyRegion
    {P R : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P R a s)
    {A h Q b : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hh : A ≤ h * Q)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion E.outputMetric h x)
    (hscalar : ∀ x, metricScalarAt E.outputMetric x ≤ b * Q) :
    let K := 2 * Real.sqrt 3 * (max b 0 / 2 + max b (Real.exp 4 / A))
    ∃ G : R.ClosedSlab s (s + compactCurvatureControlTime 3 K / Q),
      G.flow.base.metric s = E.outputMetric ∧
      ∀ t ∈ Icc s (s + compactCurvatureControlTime 3 K / Q), ∀ x : R.Carrier,
        Real.sqrt (normSq0S (G.flow.base.metric t) x 4 (metricRm04 (G.flow.base.metric t) x)) ≤
          Real.sqrt (2 * K ^ 2 + 1) * Q := by
  let K := 2 * Real.sqrt 3 * (max b 0 / 2 + max b (Real.exp 4 / A))
  obtain ⟨T, hT, F, hbound⟩ :=
    exists_compact_flow_of_normalized_scalar_bound_of_fixedHamiltonIveyRegion
      E.outputMetric hA hQ hh hfixed hscalar
  have htime : 0 < compactCurvatureControlTime 3 K / Q :=
    div_pos (compactCurvatureControlTime_pos 3 K) hQ
  have hjoint := metricCLMSection_jointContMDiffOn_of_chartGram_on
    F.S.family.metric (Ico 0 T) F.joint
  let G := OrientedThreeStage.ClosedSlab.ofClosedOpen R F.time_pos F.S F.isSolution
    hjoint htime hT
  have hstart : G.flow.base.metric 0 = E.outputMetric := F.start
  have h : ∃ H : R.ClosedSlab (0 + s) (compactCurvatureControlTime 3 K / Q + s),
      H.flow.base.metric s = E.outputMetric ∧
      ∀ t ∈ Icc s (s + compactCurvatureControlTime 3 K / Q), ∀ x : R.Carrier,
        Real.sqrt (normSq0S (H.flow.base.metric t) x 4 (metricRm04 (H.flow.base.metric t) x)) ≤
          Real.sqrt (2 * K ^ 2 + 1) * Q := by
    refine ⟨G.timeTranslate s, ?_, ?_⟩
    · rw [OrientedThreeStage.ClosedSlab.timeTranslate_metric, sub_self]
      exact hstart
    · intro t ht x
      rw [OrientedThreeStage.ClosedSlab.timeTranslate_metric]
      exact hbound (t - s) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩ x
  rw [zero_add, add_comm (compactCurvatureControlTime 3 K / Q) s] at h
  exact h

theorem curvature_bound_of_normalized_scalar_bound_of_fixedHamiltonIveyRegion
    {g : SmoothRiemannianMetric ThreeModel M} {T A a Q b : ℝ} (F : FlowTo g T)
    (hA : 0 < A) (hQ : 0 < Q) (ha : A ≤ a * Q)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion g a x)
    (hscalar : ∀ x, metricScalarAt g x ≤ b * Q) :
    let K := 2 * Real.sqrt 3 * (max b 0 / 2 + max b (Real.exp 4 / A))
    ∀ t ∈ Icc 0 (compactCurvatureControlTime 3 K / Q), t < T → ∀ x : M,
      Real.sqrt (normSq0S (F.S.base.metric t) x 4 (metricRm04 (F.S.base.metric t) x)) ≤
        Real.sqrt (2 * K ^ 2 + 1) * Q := by
  obtain ⟨U, hU, G, hbound⟩ :=
    exists_compact_flow_of_normalized_scalar_bound_of_fixedHamiltonIveyRegion
      g hA hQ ha hfixed hscalar
  dsimp only
  intro t ht htT x
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by omega⟩
  have heq : F.S.base.metric t = G.S.base.metric t :=
    flow_to_eq F G ht.1 htT (ht.2.trans_lt hU)
  rw [heq]
  exact hbound t ht x

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end ControlledRestartSource
