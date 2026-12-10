module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.InitialScalarBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.InitialScalarBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.SlabScalarLowerBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.EventGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.GeneralCanonicalFromSmallScale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialFundamentalGroup
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SmallScaleFromDegree
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCapFreeFactor
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctionExistenceReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TubeFreeFactors
public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteFreeFactors
public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FixedFactorComparison
public import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumSmooth

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set _root_.Manifold
open scoped _root_.Manifold ContDiff ENNReal NNReal
noncomputable section
universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def GeometricHorizonProduction (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ (p₀ : CutoffParameters) (v : ℝ) (Inv : RetainedCoreHistory.{u} → Prop),
      0 < v ∧ Inv (RetainedCoreHistory.atZero P g) ∧
      ∀ H : RetainedCoreHistory.{u}, InitialIdentification P g H.toHistory → Inv H →
        ∀ p : CutoffParameters,
        H.time (Fin.last H.eventCount) = H.horizon → H.horizon < B →
        p.fixed = p₀.fixed → p.modelRadius = p₀.modelRadius →
        p.modelOrder = p₀.modelOrder → p.modelAccuracy = p₀.modelAccuracy →
        p.recenterConstant = p₀.recenterConstant →
        (∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p) →
        (∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) →
          (∀ i : Fin H.eventCount,
            (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) →
          (∀ i : Fin H.eventCount,
            ∃ F : Set (H.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier
                (H.coreEvent i).outputMetric univ +
                  ENNReal.ofReal ((Nat.card (H.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.coreEvent i).incoming.terminalRegularOpen
                (H.coreEvent i).terminal.metric F) →
        ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) s), s ≤ B →
          G.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount) → G.SingularEndpoint →
          ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
            (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
              (H.time (Fin.last H.eventCount)) s)
            (hinit : E.toMetricCutCapEvent.incoming.flow.metric
              (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
            (q : CutoffParameters),
            E.incoming = G ∧ Inv (H.appendEvent E.incoming.lt E hinit) ∧
            q.fixed = p.fixed ∧ q.modelRadius = p.modelRadius ∧
            q.modelOrder = p.modelOrder ∧ q.modelAccuracy = p.modelAccuracy ∧
            q.recenterConstant = p.recenterConstant ∧
            Nonempty (GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
              (Fin.last H.eventCount) q) ∧ E.transition.boundaryFrameReversing ∧
            E.toMetricCutCapEvent.poincareStandardDiscarded ∧
            DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry E.toMetricCutCapEvent ∧
            ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen
                E.terminal.metric F

theorem geometric_horizon_production_of_strong
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (hstep : CanonicalNeighborhood.UniformDebitSurgeryStepStrong P₀ g₀)
    (hcn : CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P₀ g₀) :
    GeometricHorizonProduction P₀ g₀ := by
  obtain ⟨εbar, hεbar, hcn⟩ := hcn
  intro B hB
  obtain ⟨Λ, hΛ, hstepB⟩ := hstep B εbar hB hεbar
  obtain ⟨_, _, _, _, q₀, _, δ₀, ρ₀, ε₀, D₀, m₀, Ctime, _, _, _, -, -, -, -, hq₀, -, hδ₀, hρ₀,
    hε₀, hD₀, -, -, hcl₀⟩ := hcn B (min (1 / 22) εbar) Λ hB (lt_min (by norm_num) hεbar)
      ((min_le_left _ _).trans_lt (by norm_num)) (min_le_right _ _) hΛ
  obtain ⟨ε, hε, hε', hεbarε, hstepε⟩ := hstepB Ctime
  obtain ⟨C1, C2, C1s, C2s, q₁, τmin, δ₁, ρ₁, ε₁, D₁, m₁, _, Cgrad, κ, a₀, hC1, hC2, hC1s, hC2s,
    -, hτ, hδ₁, hρ₁, hε₁, -, hκ, ha₀, hcl₁⟩ := hcn B ε Λ hB hε hε' hεbarε hΛ
  obtain ⟨p₀, δbound, ρbound, v, hacc, hD, hm, -, hδle, -, hρle, hΛle, hv, hnext⟩ :=
    hstepε C1 C2 C1s C2s (max q₀ q₁) τmin (min δ₀ δ₁) (min ρ₀ ρ₁) (min ε₀ ε₁) (max D₀ D₁)
      (max m₀ m₁) Cgrad κ a₀ hC1 hC2 hC1s hC2s (lt_max_of_lt_left hq₀) hτ (lt_min hδ₀ hδ₁)
      (lt_min hρ₀ hρ₁) (lt_min hε₀ hε₁) (lt_max_of_lt_left hD₀) hκ ha₀
  refine ⟨p₀, v, fun H => H.hasCanonicalCutoffRecords p₀ δbound ρbound, hv,
    RetainedCoreHistory.hasCanonicalCutoffRecords_atZero P₀ g₀ p₀ δbound ρbound, ?_⟩
  intro H initial hInv p htime hhor hpf hpD hpm hpε hpc _ _ _ _ s G hs hinit hsing
  rw [le_min_iff] at hacc hδle hρle
  rw [max_le_iff] at hD hm
  obtain ⟨hderiv, -, -, -, -, -, hslab₀⟩ :=
    hcl₀ p₀ δbound ρbound hacc.1 hD.1 hm.1 hδle.1 hρle.1 hΛle H initial htime hhor hInv
  obtain ⟨-, hgrad, hcan, hspat, hpinch, hnc, hslab₁⟩ :=
    hcl₁ p₀ δbound ρbound hacc.2 hD.2 hm.2 hδle.2 hρle.2 hΛle H initial htime hhor hInv
  obtain ⟨hderivG, -⟩ := hslab₀ s G hs hinit hsing
  obtain ⟨-, hgradG, hcanG, hspatG, hncG⟩ := hslab₁ s G hs hinit hsing
  obtain ⟨Q, E, hinitE, q, hEG, hInvK, hqf, hqD, hqm, hqε, hqc, hrec, hbfr, hctrl, hdebit⟩ :=
    hnext H initial htime hhor hInv
      (fun j y t ht hR => hderiv j y t ht ((le_max_left _ _).trans_lt hR))
      (fun j => (H.toHistory.event j).incoming.gradientBoundBefore_of_threshold_le
        (le_max_right _ _) (hgrad j))
      (fun j => (H.toHistory.event j).incoming.canonicalBefore_of_threshold_le
        (le_max_right _ _) (hcan j))
      (fun j => (H.toHistory.event j).incoming.spatiallyCanonicalBefore_of_threshold_le
        (le_max_right _ _) (hspat j))
      hpinch hnc s G hs hinit hsing
      (fun y t ht hR => hderivG y t ht ((le_max_left _ _).trans_lt hR))
      (G.gradientBoundBefore_of_threshold_le (le_max_right _ _) hgradG)
      (fun y t ht hR hτ => hcanG y t ht ((le_max_right _ _).trans_lt hR) hτ)
      (G.spatiallyCanonicalBefore_of_threshold_le (le_max_right _ _) hspatG) hncG
  exact ⟨Q, E, hinitE, q, hEG, hInvK, hqf.trans hpf.symm, hqD.trans hpD.symm,
    hqm.trans hpm.symm, hqε.trans hpε.symm, hqc.trans hpc.symm, hrec, hbfr, hctrl,
    DifferentialGeometry.RicciFlow.Surgery.metric_event_geometry E.toMetricCutCapEvent hbfr hctrl, hdebit⟩

theorem geometric_horizon_production
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hcn : CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P g) :
    GeometricHorizonProduction P g :=
  geometric_horizon_production_of_strong P g (Contract.uniform_debit_surgery_step P g) hcn

end
end DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set _root_.MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal
noncomputable section
universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem prefix_stage_zero_eq {H K : EventData.ObservedHistory.{u}} (h : H.IsPrefixOf K) :
    K.stage 0 = H.stage 0 := by
  have hh := h.presentation.stage_eq 0
  simpa only [Fin.cast_zero, EventData.ObservedHistory.restrict_stage_zero] using hh

theorem initial_scalar_barrier_for_stage
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ c : ℝ, 0 < c ∧ Extinction.Families.InitialScalarBarrier g c := by
  cases isEmpty_or_nonempty P.Carrier with
  | inl h =>
    let := h
    exact ⟨1,one_pos,fun x => isEmptyElim x⟩
  | inr h =>
    let := h
    exact exists_initialScalarBarrier_of_compact g

theorem finite_geometric_horizon_of_production
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hproduce : GeometricHorizonProduction P g) (B : ℝ) (hB : 0 < B) :
    ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
      (p : CutoffParameters), K.horizon = B ∧
      (InitialIdentification.atZero P g).IsPrefixOf A ∧
      Nonempty (∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      ∀ i : Fin K.eventCount,
        DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (K.coreEvent i).toMetricCutCapEvent := by
  classical
  obtain ⟨c,hc,hscalar0⟩ := initial_scalar_barrier_for_stage P g
  obtain ⟨p₀,v,Inv,hv,hInv,hstep⟩ := hproduce B hB
  let H₀ := RetainedCoreHistory.atZero P g
  let S : Set (RetainedCoreHistory.{u}) := {H |
    H₀.toHistory.IsPrefixOf H.toHistory ∧ H.horizon ≤ B ∧
    H.time (Fin.last H.eventCount) = H.horizon ∧ Inv H ∧
    ∃ p : CutoffParameters,
      p.fixed = p₀.fixed ∧ p.modelRadius = p₀.modelRadius ∧
      p.modelOrder = p₀.modelOrder ∧ p.modelAccuracy = p₀.modelAccuracy ∧
      p.recenterConstant = p₀.recenterConstant ∧
      Nonempty (∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p) ∧
      (∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin H.eventCount,
        (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      ∀ i : Fin H.eventCount,
        ∃ F : Set (H.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier
            (H.coreEvent i).outputMetric univ +
              ENNReal.ofReal ((Nat.card (H.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.coreEvent i).incoming.terminalRegularOpen
            (H.coreEvent i).terminal.metric F}
  have hzero : H₀ ∈ S := by
    refine ⟨EventData.ObservedHistory.IsPrefixOf.refl _, hB.le, rfl, hInv, p₀, rfl, rfl, rfl, rfl, rfl,
      ⟨fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
  have hex : ∀ H ∈ S, ∃ p : CutoffParameters,
      p.fixed = p₀.fixed ∧ p.modelRadius = p₀.modelRadius ∧
      p.modelOrder = p₀.modelOrder ∧ p.modelAccuracy = p₀.modelAccuracy ∧
      p.recenterConstant = p₀.recenterConstant ∧
      Nonempty (∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p) ∧
      (∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin H.eventCount,
        (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      ∀ i : Fin H.eventCount,
        ∃ F : Set (H.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier
            (H.coreEvent i).outputMetric univ +
              ENNReal.ofReal ((Nat.card (H.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.coreEvent i).incoming.terminalRegularOpen
            (H.coreEvent i).terminal.metric F := fun H hH => hH.2.2.2.2
  choose p hfixed hradius horder haccuracy hrecenter hrecords hbfr hctrl hdebit using hex
  have hclosed : ∀ H ∈ S, H.horizon < B →
      ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
        (H.time (Fin.last H.eventCount)) s), s ≤ B →
        G.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount) → G.SingularEndpoint →
        ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
          (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
            (H.time (Fin.last H.eventCount)) s)
          (hinit : E.toMetricCutCapEvent.incoming.flow.metric
            (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount)),
          E.incoming = G ∧ H.appendEvent E.incoming.lt E hinit ∈ S := by
    intro H hH hHB s G hs hinit hsing
    let A := (InitialIdentification.atZero P g).ofStageZero
      (prefix_stage_zero_eq hH.1) (initialMetric_heq_of_isPrefixOf hH.1)
    obtain ⟨Q, E, hE, q, hincoming, hInvNext, hqfixed, hqradius, hqorder, hqaccuracy, hqrecenter,
      ⟨R⟩, hbfrE, hctrlE, hgeometryE, F, hF, hvol⟩ :=
      hstep H A hH.2.2.2.1 (p H hH) hH.2.2.1 hHB (hfixed H hH) (hradius H hH) (horder H hH)
        (haccuracy H hH) (hrecenter H hH) (Classical.choice (hrecords H hH))
        (hbfr H hH) (hctrl H hH) (hdebit H hH) s G hs hinit hsing
    refine ⟨Q, E, hE, hincoming, ?_⟩
    let K := H.appendEvent E.incoming.lt E hE
    have hp : H.toHistory.IsPrefixOf K.toHistory :=
      H.appendEvent_isPrefixOf E.incoming.lt E hE (hH.2.2.1 ▸ E.incoming.lt)
        (H.appendEventCompatible_of_time_eq_horizon E hH.2.2.1)
    refine ⟨hH.1.trans hp, hs, H.appendEvent_time_last E.incoming.lt E hE, hInvNext,
      (p H hH).spliceAt q s, hfixed H hH, hradius H hH, horder H hH,
      haccuracy H hH, hrecenter H hH, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hR := R.spliceParametersAt hqfixed hqradius hqorder hqaccuracy hqrecenter
        have ht : (H.appendEvent E.incoming.lt E hE).toHistory.time
            (Fin.last H.eventCount).succ = s :=
          H.appendEvent_time_last E.incoming.lt E hE
        exact Eq.mp (congrArg
          (fun q' => GeometricCutoffRecord (H.appendEvent E.incoming.lt E hE).toHistory
            (Fin.last H.eventCount) q') (congrArg ((p H hH).spliceAt q) ht)) hR
      · apply (GeometricCutoffRecord.appendEvent E.incoming.lt E hE
          (Classical.choice (hrecords H hH) j)).spliceParametersOfNe
        have ht : (H.appendEvent E.incoming.lt E hE).toHistory.time j.castSucc.succ =
            H.time j.succ := H.appendEvent_time_castSucc E.incoming.lt E hE j.succ
        intro heq
        exact (ne_of_lt ((H.time_strictMono.monotone (Fin.le_last j.succ)).trans_lt
          E.incoming.lt)) (ht.symm.trans heq)
    · intro i
      exact (H.appendEvent_boundaryFrameReversing_and_poincareStandardDiscarded
        E.incoming.lt E hE (hbfr H hH) (hctrl H hH) hbfrE hctrlE i).1
    · intro i
      exact (H.appendEvent_boundaryFrameReversing_and_poincareStandardDiscarded
        E.incoming.lt E hE (hbfr H hH) (hctrl H hH) hbfrE hctrlE i).2
    · exact H.appendEvent_compact_volume_debit E.incoming.lt E hE v
        (hdebit H hH) ⟨F, hF, hvol⟩
  have hscalar : ∀ K ∈ S, ∀ i : Fin K.eventCount,
      ∀ t ∈ Ico (K.time i.castSucc) (K.time i.succ),
      ∀ x : (K.stage i.castSucc).Carrier,
        -(3 / (2 * c)) ≤ metricScalarAt ((K.coreEvent i).incoming.flow.metric t) x := by
    intro K hK i t ht x
    let A' := (InitialIdentification.atZero P g).ofStageZero (prefix_stage_zero_eq hK.1)
      (initialMetric_heq_of_isPrefixOf hK.1)
    have hstage := DifferentialGeometry.RicciFlow.stageInitial_scalarLowerBound_of_history
      (Classical.choice (hrecords K hK)) hc (A'.stageZero_scalarLowerBound hscalar0)
    have hinit : ∀ y : (K.stage i.castSucc).Carrier,
        -3 / (2 * (K.time i.castSucc + c)) ≤
          metricScalarAt ((K.coreEvent i).incoming.flow.metric (K.time i.castSucc)) y := by
      intro y
      change -3 / (2 * (K.time i.castSucc + c)) ≤
        metricScalarAt ((K.coreEvent i).toMetricCutCapEvent.incoming.flow.metric
          (K.time i.castSucc)) y
      rw [K.event_initial i]
      exact hstage i.castSucc y
    have hbound := DifferentialGeometry.RicciFlow.incomingSlab_scalarLowerBarrier_le
      (K.toHistory.time_nonneg i.castSucc) hc (K.coreEvent i).incoming hinit ht x
    have ht0 : 0 ≤ t := (K.toHistory.time_nonneg i.castSucc).trans ht.1
    have hd : 3 / (2 * (t + c)) ≤ 3 / (2 * c) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hneg : -(3 / (2 * c)) ≤ -3 / (2 * (t + c)) := by
      simpa only [neg_div] using neg_le_neg hd
    exact hneg.trans hbound
  obtain ⟨J,hJ,hJB | ⟨hJB,G,hG,hprefix⟩⟩ :=
    H₀.exists_closedSlab_extension_to_horizon_of_volume_debit S hzero
      (by positivity : 0 ≤ 3 / (2 * c)) hv
      (fun K hK => hK.1) (fun K hK => hK.2.1) (fun K hK => hK.2.2.1)
      hscalar hdebit hclosed
  · let A := (InitialIdentification.atZero P g).ofStageZero
      (prefix_stage_zero_eq hJ.1) (initialMetric_heq_of_isPrefixOf hJ.1)
    refine ⟨J,A,p J hJ,hJB,?_,hrecords J hJ,hbfr J hJ,hctrl J hJ,?_⟩
    · exact ⟨hJ.1,((InitialIdentification.atZero P g).map_of_stageZero_heq _ _).symm⟩
    · intro i
      exact DifferentialGeometry.RicciFlow.Surgery.metric_event_geometry (J.coreEvent i).toMetricCutCapEvent
        (hbfr J hJ i) (hctrl J hJ i)
  · let K := J.extendHorizon B hJB G hG
    let A := (InitialIdentification.atZero P g).ofStageZero
      (prefix_stage_zero_eq hprefix) (initialMetric_heq_of_isPrefixOf hprefix)
    refine ⟨K,A,p J hJ,rfl,?_,?_,hbfr J hJ,hctrl J hJ,?_⟩
    · exact ⟨hprefix,((InitialIdentification.atZero P g).map_of_stageZero_heq _ _).symm⟩
    · refine ⟨fun i => ?_⟩
      exact GeometricCutoffRecord.extendHorizon B hJB G hG
        (Classical.choice (hrecords J hJ) i)
    · intro i
      exact DifferentialGeometry.RicciFlow.Surgery.metric_event_geometry (K.coreEvent i).toMetricCutCapEvent
        (hbfr J hJ i) (hctrl J hJ i)

theorem finite_geometric_horizon
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hcn : CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P g) (B : ℝ) (hB : 0 < B) :
    ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
      (p : CutoffParameters), K.horizon = B ∧
      (InitialIdentification.atZero P g).IsPrefixOf A ∧
      Nonempty (∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      ∀ i : Fin K.eventCount,
        DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (K.coreEvent i).toMetricCutCapEvent :=
  finite_geometric_horizon_of_production P g (geometric_horizon_production P g hcn) B hB

end
end DifferentialGeometry.RicciFlow.Surgery

noncomputable section
open scoped Manifold
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem general_strong_canonical_of_history_degree
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hdegree : ∃ N : ℕ, 0 < N ∧ UniformHistoryDegreeBound P g N) :
    CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P g := by
  obtain ⟨N,hN,hbound⟩ := hdegree
  exact general_strong_canonical_of_small_scale P g
    (Noncollapsing.smallScaleNoncollapsingThroughSurgery_of_historyDegreeBound P g N hN hbound)

theorem finite_geometric_horizon_of_history_degree
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hdegree : ∃ N : ℕ, 0 < N ∧ UniformHistoryDegreeBound P g N) (B : ℝ) (hB : 0 < B) :
    ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
      (p : CutoffParameters), K.horizon = B ∧
      (InitialIdentification.atZero P g).IsPrefixOf A ∧
      Nonempty (∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      ∀ i : Fin K.eventCount,
        DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (K.coreEvent i).toMetricCutCapEvent :=
  finite_geometric_horizon P g (general_strong_canonical_of_history_degree P g hdegree) B hB

end DifferentialGeometry.RicciFlow.Surgery
end

noncomputable section
open Set DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

def InitialFiniteFreeFactorBound (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (N : ℕ) : Prop :=
  ∀ (p : P.Carrier) (G : Type u) [Group G], Finite G →
    DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor G (FundamentalGroup P.Carrier p) → Nat.card G ≤ N

theorem completed_history_freeFactor {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (H : RetainedCoreHistory.{u}) (hinit : InitialIdentification P g H.toHistory)
    (hc : ∀ i : Fin H.eventCount, Nonempty (ThreeManifold.Surgery.SmoothCutCapCompletion (H.coreEvent i).transition))
    (j : Fin (H.eventCount + 1)) (q : (H.stage j).Carrier) :
    ∃ p : P.Carrier, DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor (FundamentalGroup (H.stage j).Carrier q)
      (FundamentalGroup P.Carrier p) := by
  induction j using Fin.induction with
  | zero =>
      let e := fundamentalGroupMulEquivOfHomotopyEquiv
        hinit.map.symm.toHomeomorph.toHomotopyEquiv q (hinit.map.symm q) rfl
      exact ⟨hinit.map.symm q, (DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor.refl _).congr (MulEquiv.refl _) e⟩
  | succ i ih =>
      obtain ⟨h⟩ := hc i
      obtain ⟨p, hp⟩ := DifferentialGeometry.Topology.SphericalCutCapTransition.retained_freeFactor
        (ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition (H.coreEvent i).transition h) q
      obtain ⟨p₀, h₀⟩ := ih p
      exact ⟨p₀, hp.trans h₀⟩

theorem stage_degree_of_freeFactor_ancestry {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} (N : ℕ)
    (hb : InitialFiniteFreeFactorBound P N)
    (ha : ∀ q : Q.Carrier, ∃ p : P.Carrier,
      DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor (FundamentalGroup Q.Carrier q) (FundamentalGroup P.Carrier p)) :
    StageFiniteDegreeBound Q N := by
  intro U x hU y hfinite
  let M := Q.toClosedOrientedManifold
  have heq : U = M.componentSet (ConnectedComponents.mk x) := by
    exact hU.trans (M.componentSet_mk (show M.Carrier from x)).symm
  let e : U ≃ₜ (M.component (ConnectedComponents.mk x)).Carrier := Homeomorph.setCongr heq
  let a := (fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv y (e y) rfl).trans
    (DifferentialGeometry.RicciFlow.Surgery.componentFundamentalGroupEquiv M _ (e y))
  obtain ⟨p, hp⟩ := ha y.val
  exact hb p (FundamentalGroup U y) hfinite
    (hp.congr a.symm (MulEquiv.refl _))

theorem uniformHistoryDegree_of_completed_freeFactorBound
    (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (N : ℕ)
    (hb : InitialFiniteFreeFactorBound P N)
    (hc : ∀ (H : RetainedCoreHistory.{u}) {B : ℝ} {p : CutoffParameters} {δ ρ : ℝ},
      H.InCutoffClass g B p δ ρ → ∀ i : Fin H.eventCount,
        Nonempty (ThreeManifold.Surgery.SmoothCutCapCompletion (H.coreEvent i).transition)) :
    UniformHistoryDegreeBound P g N := by
  intro H B p δ ρ hH j
  exact stage_degree_of_freeFactor_ancestry N hb
    (completed_history_freeFactor H hH.1.some (hc H hH) j)

theorem general_strong_canonical_of_completed_freeFactorBound
    (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (N : ℕ) (hN : 0 < N)
    (hb : InitialFiniteFreeFactorBound P N)
    (hc : ∀ (H : RetainedCoreHistory.{u}) {B : ℝ} {p : CutoffParameters} {δ ρ : ℝ},
      H.InCutoffClass g B p δ ρ → ∀ i : Fin H.eventCount,
        Nonempty (ThreeManifold.Surgery.SmoothCutCapCompletion (H.coreEvent i).transition)) :
    CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P g :=
  general_strong_canonical_of_history_degree P g
    ⟨N, hN, uniformHistoryDegree_of_completed_freeFactorBound P g N hb hc⟩

end DifferentialGeometry.RicciFlow.Surgery
end

noncomputable section
open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem initial_component_card_bound (P : ThreeManifold.EventData.OrientedThreeStage.{u}) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : P.Carrier, Nat.card (FundamentalGroup P.Carrier p) ≤ N := by
  classical
  let M := P.toClosedOrientedManifold
  let : Finite (ConnectedComponents M.Carrier) := M.finite_components
  let : Fintype (ConnectedComponents M.Carrier) := Fintype.ofFinite _
  let x : ∀ c : ConnectedComponents M.Carrier, (M.component c).Carrier :=
    fun c => Classical.choice inferInstance
  let d : ConnectedComponents M.Carrier → ℕ :=
    fun c => Nat.card (FundamentalGroup (M.component c).Carrier (x c))
  refine ⟨1 + ∑ c, d c, by omega, ?_⟩
  intro p
  let c := ConnectedComponents.mk (show M.Carrier from p)
  let y : (M.component c).Carrier := ⟨p, rfl⟩
  let e := (DifferentialGeometry.RicciFlow.Surgery.componentFundamentalGroupEquiv M c y).symm.trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (x c))
  have he : Nat.card (FundamentalGroup P.Carrier p) = d c := Nat.card_congr e.toEquiv
  rw [he]
  have hs : d c ≤ ∑ a, d a := Finset.single_le_sum (fun a _ => Nat.zero_le (d a)) (Finset.mem_univ c)
  omega

theorem initial_freeFactorBound_of_finite_groups (P : ThreeManifold.EventData.OrientedThreeStage.{u})
    (hf : ∀ p : P.Carrier, Finite (FundamentalGroup P.Carrier p)) :
    ∃ N : ℕ, 0 < N ∧ InitialFiniteFreeFactorBound P N := by
  obtain ⟨N, hN, hb⟩ := initial_component_card_bound P
  refine ⟨N, hN, ?_⟩
  intro p G hG hfinite hfactor
  let := hf p
  rcases DifferentialGeometry.Topology.Algebra.Group.FreeProduct.finite_freeFactor_card_dichotomy hfactor with hcard | hcard
  · rw [hcard]
    omega
  · rw [hcard]
    exact hb p

theorem uniformHistoryDegree_of_finite_initial_groups
    (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hf : ∀ p : P.Carrier, Finite (FundamentalGroup P.Carrier p))
    (hc : ∀ (H : RetainedCoreHistory.{u}) {B : ℝ} {p : CutoffParameters} {δ ρ : ℝ},
      H.InCutoffClass g B p δ ρ → ∀ i : Fin H.eventCount,
        Nonempty (ThreeManifold.Surgery.SmoothCutCapCompletion (H.coreEvent i).transition)) :
    ∃ N : ℕ, 0 < N ∧ UniformHistoryDegreeBound P g N := by
  obtain ⟨N, hN, hb⟩ := initial_freeFactorBound_of_finite_groups P hf
  exact ⟨N, hN, uniformHistoryDegree_of_completed_freeFactorBound P g N hb hc⟩

theorem general_strong_canonical_of_finite_initial_groups
    (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hf : ∀ p : P.Carrier, Finite (FundamentalGroup P.Carrier p))
    (hc : ∀ (H : RetainedCoreHistory.{u}) {B : ℝ} {p : CutoffParameters} {δ ρ : ℝ},
      H.InCutoffClass g B p δ ρ → ∀ i : Fin H.eventCount,
        Nonempty (ThreeManifold.Surgery.SmoothCutCapCompletion (H.coreEvent i).transition)) :
    CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P g :=
  general_strong_canonical_of_history_degree P g
    (uniformHistoryDegree_of_finite_initial_groups P g hf hc)

end DifferentialGeometry.RicciFlow.Surgery
end

noncomputable section
open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem retained_history_freeFactor {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (H : RetainedCoreHistory.{u}) (hinit : InitialIdentification P g H.toHistory)
    (j : Fin (H.eventCount + 1)) (q : (H.stage j).Carrier) :
    ∃ p : P.Carrier, DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor (FundamentalGroup (H.stage j).Carrier q)
      (FundamentalGroup P.Carrier p) := by
  induction j using Fin.induction with
  | zero =>
      let e := fundamentalGroupMulEquivOfHomotopyEquiv
        hinit.map.symm.toHomeomorph.toHomotopyEquiv q (hinit.map.symm q) rfl
      exact ⟨hinit.map.symm q, (DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor.refl _).congr (MulEquiv.refl _) e⟩
  | succ i ih =>
      obtain ⟨p, hp⟩ := DifferentialGeometry.RicciFlow.Surgery.smooth_retained_freeFactor (H.coreEvent i).transition q
      obtain ⟨p₀, h₀⟩ := ih p
      exact ⟨p₀, hp.trans h₀⟩

theorem uniformHistoryDegree_of_initial_freeFactorBound
    (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (N : ℕ)
    (hb : InitialFiniteFreeFactorBound P N) : UniformHistoryDegreeBound P g N := by
  intro H B p δ ρ hH j
  exact stage_degree_of_freeFactor_ancestry N hb
    (retained_history_freeFactor H hH.1.some j)

theorem strong_canonical_of_initial_freeFactorBound
    (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (N : ℕ) (hN : 0 < N)
    (hb : InitialFiniteFreeFactorBound P N) : CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P g :=
  general_strong_canonical_of_history_degree P g
    ⟨N, hN, uniformHistoryDegree_of_initial_freeFactorBound P g N hb⟩

theorem uniform_history_degree_of_finite_initial_groups
    (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hf : ∀ p : P.Carrier, Finite (FundamentalGroup P.Carrier p)) :
    ∃ N : ℕ, 0 < N ∧ UniformHistoryDegreeBound P g N := by
  obtain ⟨N, hN, hb⟩ := initial_freeFactorBound_of_finite_groups P hf
  exact ⟨N, hN, uniformHistoryDegree_of_initial_freeFactorBound P g N hb⟩

theorem strong_canonical_of_finite_initial_groups
    (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hf : ∀ p : P.Carrier, Finite (FundamentalGroup P.Carrier p)) :
    CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P g :=
  general_strong_canonical_of_history_degree P g
    (uniform_history_degree_of_finite_initial_groups P g hf)

end DifferentialGeometry.RicciFlow.Surgery
end

noncomputable section
open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem initial_finite_freeFactor_bound (P : ThreeManifold.EventData.OrientedThreeStage.{u}) :
    ∃ N : ℕ, 0 < N ∧ InitialFiniteFreeFactorBound P N := by
  classical
  let M := P.toClosedOrientedManifold
  let : Finite (ConnectedComponents M.Carrier) := M.finite_components
  let : Fintype (ConnectedComponents M.Carrier) := Fintype.ofFinite _
  let x : ∀ c : ConnectedComponents M.Carrier, (M.component c).Carrier :=
    fun c => Classical.choice inferInstance
  have h : ∀ c : ConnectedComponents M.Carrier, ∃ N : ℕ, 1 ≤ N ∧
      ∀ (A : Type u) [Group A] [Finite A],
      DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor A (FundamentalGroup P.Carrier (x c).val) → Nat.card A ≤ N :=
    fun c => DifferentialGeometry.Topology.Algebra.Group.FreeProduct.exists_finite_freeFactor_order_bound
      (initial_finiteIndecomposablePresentation P (x c).val)
  choose d hd hb using h
  refine ⟨1 + ∑ c, d c, by omega, ?_⟩
  intro p A hA hfinite hfactor
  let := hfinite
  let c := ConnectedComponents.mk (show M.Carrier from p)
  let y : (M.component c).Carrier := ⟨p, rfl⟩
  let e := (DifferentialGeometry.RicciFlow.Surgery.componentFundamentalGroupEquiv M c y).symm.trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (x c)).trans
      (DifferentialGeometry.RicciFlow.Surgery.componentFundamentalGroupEquiv M c (x c)))
  have he : DifferentialGeometry.Topology.Algebra.Group.FreeProduct.IsFreeFactor A (FundamentalGroup P.Carrier (x c).val) :=
    hfactor.congr (MulEquiv.refl A) e
  have hcard := hb c A he
  have hs : d c ≤ ∑ a, d a :=
    Finset.single_le_sum (fun a _ => Nat.zero_le (d a)) (Finset.mem_univ c)
  omega

theorem general_uniform_history_degree (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ N : ℕ, 0 < N ∧ UniformHistoryDegreeBound P g N := by
  obtain ⟨N, hN, hb⟩ := initial_finite_freeFactor_bound P
  exact ⟨N, hN, uniformHistoryDegree_of_initial_freeFactorBound P g N hb⟩

end DifferentialGeometry.RicciFlow.Surgery
end

noncomputable section
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem general_small_scale_noncollapsing (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    Noncollapsing.SmallScaleNoncollapsingThroughSurgery P g := by
  obtain ⟨N, hN, hb⟩ := general_uniform_history_degree P g
  exact Noncollapsing.smallScaleNoncollapsingThroughSurgery_of_historyDegreeBound P g N hN hb

theorem general_strong_canonical (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    CanonicalNeighborhood.CanonicalNeighborhoodsThroughSurgeryStrong P g :=
  general_strong_canonical_of_small_scale P g (general_small_scale_noncollapsing P g)

theorem general_finite_geometric_horizon
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) (hB : 0 < B) :
    ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
      (p : CutoffParameters), K.horizon = B ∧
      (InitialIdentification.atZero P g).IsPrefixOf A ∧
      Nonempty (∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      ∀ i : Fin K.eventCount,
        DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (K.coreEvent i).toMetricCutCapEvent :=
  finite_geometric_horizon P g (general_strong_canonical P g) B hB

theorem finite_geometric_horizon_of_small_scale
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hsmall : Noncollapsing.SmallScaleNoncollapsingThroughSurgery P g) (B : ℝ) (hB : 0 < B) :
    ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
      (p : CutoffParameters), K.horizon = B ∧
      (InitialIdentification.atZero P g).IsPrefixOf A ∧
      Nonempty (∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin K.eventCount, (K.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      ∀ i : Fin K.eventCount,
        DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (K.coreEvent i).toMetricCutCapEvent :=
  finite_geometric_horizon P g (general_strong_canonical_of_small_scale P g hsmall) B hB

end DifferentialGeometry.RicciFlow.Surgery
