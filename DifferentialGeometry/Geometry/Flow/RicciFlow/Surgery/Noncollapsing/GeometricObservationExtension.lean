module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.FiniteObservationContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.MarkedContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.GeneralCanonicalProduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordSplicingPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry

public section

set_option autoImplicit false

noncomputable section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set _root_.Manifold
open scoped _root_.Manifold ContDiff ENNReal NNReal

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_geometric_observation_step
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) (hB : 0 < B) :
    ∃ (p₀ : CutoffParameters) (δbound ρbound v : ℝ),
      0 < δbound ∧ 0 < ρbound ∧ 0 < v ∧
      ∀ (H : RetainedCoreHistory.{u})
        (A : InitialIdentification P g H.toHistory) (p : CutoffParameters)
        (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
        H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound old →
        ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) s), s ≤ B →
          G.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount) → G.SingularEndpoint →
          ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
            (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
              (H.time (Fin.last H.eventCount)) s)
            (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
              H.initialMetric (Fin.last H.eventCount))
            (A' : InitialIdentification P g (H.appendEvent E.incoming.lt E hinit).toHistory)
            (q : CutoffParameters)
            (new : GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
              (Fin.last H.eventCount) q)
            (records : ∀ i : Fin (H.appendEvent E.incoming.lt E hinit).eventCount,
              GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory i
                (p.spliceAfter q H.horizon)),
            E.incoming = G ∧ H.horizon < s ∧ A.IsPrefixOf A' ∧
            (q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
              q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
              q.recenterConstant = p₀.recenterConstant) ∧
            q.delta s ≤ δbound ∧ q.neckRadius s ≤ ρbound ∧
            (∀ b, (new.static b).hasCanonicalWindow) ∧
            (H.appendEvent E.incoming.lt E hinit).IsCanonicalCutoffRecordFamily
              p₀ δbound ρbound records ∧
            (∀ i : Fin H.eventCount,
              HEq (records i.castSucc).nominalRadius (old i).nominalRadius ∧
              HEq (records i.castSucc).delta (old i).delta ∧
              HEq (records i.castSucc).order (old i).order ∧
              HEq (records i.castSucc).neck (old i).neck ∧
              HEq (records i.castSucc).static (old i).static) ∧
            HEq (records (Fin.last H.eventCount)).nominalRadius new.nominalRadius ∧
            HEq (records (Fin.last H.eventCount)).delta new.delta ∧
            HEq (records (Fin.last H.eventCount)).order new.order ∧
            HEq (records (Fin.last H.eventCount)).neck new.neck ∧
            HEq (records (Fin.last H.eventCount)).static new.static ∧
            E.transition.boundaryFrameReversing ∧
            E.toMetricCutCapEvent.poincareStandardDiscarded ∧
            ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen
                E.terminal.metric F := by
  obtain ⟨εbar, hεbar, hcn⟩ := general_strong_canonical P g
  obtain ⟨Λ, hΛ, hstepB⟩ := Contract.uniform_debit_surgery_step P g B εbar hB hεbar
  obtain ⟨_, _, _, _, q₀, _, δ₀, ρ₀, ε₀, D₀, m₀, Ctime, _, _, _, -, -, -, -, hq₀, -, hδ₀, hρ₀,
    hε₀, hD₀, -, -, hcl₀⟩ := hcn B (min (1 / 22) εbar) Λ hB (lt_min (by norm_num) hεbar)
      ((min_le_left _ _).trans_lt (by norm_num)) (min_le_right _ _) hΛ
  obtain ⟨ε, hε, hε', hεbarε, hstepε⟩ := hstepB Ctime
  obtain ⟨C1, C2, C1s, C2s, q₁, τmin, δ₁, ρ₁, ε₁, D₁, m₁, _, Cgrad, κ, a₀, hC1, hC2, hC1s, hC2s,
    -, hτ, hδ₁, hρ₁, hε₁, -, hκ, ha₀, hcl₁⟩ := hcn B ε Λ hB hε hε' hεbarε hΛ
  obtain ⟨p₀, δbound, ρbound, v, hacc, hD, hm, hδbound, hδle, hρbound, hρle, hΛle, hv, hnext⟩ :=
    hstepε C1 C2 C1s C2s (max q₀ q₁) τmin (min δ₀ δ₁) (min ρ₀ ρ₁) (min ε₀ ε₁) (max D₀ D₁)
      (max m₀ m₁) Cgrad κ a₀ hC1 hC2 hC1s hC2s (lt_max_of_lt_left hq₀) hτ (lt_min hδ₀ hδ₁)
      (lt_min hρ₀ hρ₁) (lt_min hε₀ hε₁) (lt_max_of_lt_left hD₀) hκ ha₀
  rw [le_min_iff] at hacc hδle hρle
  rw [max_le_iff] at hD hm
  refine ⟨p₀, δbound, ρbound, v, hδbound, hρbound, hv, ?_⟩
  intro H A p old hhor hold s G hs hinit hsing
  let J := H.prefixAt (Fin.last H.eventCount)
  let initial : InitialIdentification P g J.toHistory := A.ofStageZero rfl HEq.rfl
  have hJhor : J.horizon < B := H.time_le_horizon.trans_lt hhor
  have hInv : J.hasCanonicalCutoffRecords p₀ δbound ρbound :=
    (J.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound ρbound).mpr
      ⟨p, H.prefixRecords (Fin.last H.eventCount) old,
        H.isCanonicalCutoffRecordFamily_prefixAt (Fin.last H.eventCount) hold⟩
  obtain ⟨hderiv, -, -, -, -, -, hslab₀⟩ :=
    hcl₀ p₀ δbound ρbound hacc.1 hD.1 hm.1 hδle.1 hρle.1 hΛle J initial rfl hJhor hInv
  obtain ⟨-, hgrad, hcan, hspat, hpinch, hnc, hslab₁⟩ :=
    hcl₁ p₀ δbound ρbound hacc.2 hD.2 hm.2 hδle.2 hρle.2 hΛle J initial rfl hJhor hInv
  obtain ⟨hderivG, -⟩ := hslab₀ s G hs hinit hsing
  obtain ⟨-, hgradG, hcanG, hspatG, hncG⟩ := hslab₁ s G hs hinit hsing
  obtain ⟨Q, E, hinitE, _, hEG, hInvK, -, -, -, -, -, -, hbfr, hctrl, hdebit⟩ :=
    hnext J initial rfl hJhor hInv
      (fun j y t ht hR => hderiv j y t ht ((le_max_left _ _).trans_lt hR))
      (fun j => (J.toHistory.event j).incoming.gradientBoundBefore_of_threshold_le
        (le_max_right _ _) (hgrad j))
      (fun j => (J.toHistory.event j).incoming.canonicalBefore_of_threshold_le
        (le_max_right _ _) (hcan j))
      (fun j => (J.toHistory.event j).incoming.spatiallyCanonicalBefore_of_threshold_le
        (le_max_right _ _) (hspat j))
      hpinch hnc s G hs hinit hsing
      (fun y t ht hR => hderivG y t ht ((le_max_left _ _).trans_lt hR))
      (G.gradientBoundBefore_of_threshold_le (le_max_right _ _) hgradG)
      (fun y t ht hR hτ => hcanG y t ht ((le_max_right _ _).trans_lt hR) hτ)
      (G.spatiallyCanonicalBefore_of_threshold_le (le_max_right _ _) hspatG) hncG
  change (H.appendEvent E.incoming.lt E hinitE).hasCanonicalCutoffRecords
    p₀ δbound ρbound at hInvK
  obtain ⟨q, hqf, hqD, hqm, hqε, hqc, fine, hwin, hδ, hρ⟩ := hInvK
  let new : GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinitE).toHistory
      (Fin.last H.eventCount) q := fine (Fin.last H.eventCount)
  have hwinNew : ∀ b, (new.static b).hasCanonicalWindow := hwin (Fin.last H.eventCount)
  have htime : (H.appendEvent E.incoming.lt E hinitE).time
      (Fin.last H.eventCount).succ = s := H.appendEvent_time_last E.incoming.lt E hinitE
  have hδnew : q.delta s ≤ δbound := by
    rw [← htime]
    exact hδ (Fin.last H.eventCount)
  have hρnew : q.neckRadius s ≤ ρbound := by
    rw [← htime]
    exact hρ (Fin.last H.eventCount)
  have hsingE : E.incoming.SingularEndpoint := hEG.symm ▸ hsing
  have hfuture : H.horizon < s := singular_event_after_horizon H E hinitE hsingE
  obtain ⟨A', hA⟩ := marked_singular_event_extension H A E hinitE hsingE
  obtain ⟨records, hfamily, hOld, hNewNominal, hNewDelta, hNewOrder, hNewNeck, hNewStatic⟩ :=
    H.exists_isCanonicalCutoffRecordFamily_appendEvent_spliceAfter E.incoming.lt E hinitE
      hfuture old hold new ⟨hqf, hqD, hqm, hqε, hqc⟩ hwinNew hδnew hρnew
  exact ⟨Q, E, hinitE, A', q, new, records, hEG, hfuture, hA, ⟨hqf, hqD, hqm, hqε, hqc⟩,
    hδnew, hρnew, hwinNew, hfamily, hOld, hNewNominal, hNewDelta, hNewOrder, hNewNeck,
    hNewStatic, hbfr, hctrl, hdebit⟩

end DifferentialGeometry.RicciFlow.Surgery

end

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set _root_.MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal NNReal

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_geometric_observation_extension_preserving_control
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) (hB : 0 < B) :
    ∃ (p₀ : CutoffParameters) (δbound ρbound v : ℝ),
      0 < δbound ∧ 0 < ρbound ∧ 0 < v ∧
      ∀ (H : RetainedCoreHistory.{u})
        (A : InitialIdentification P g H.toHistory) (p : CutoffParameters)
        (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
        H.horizon ≤ B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound old →
        ∀ w : ℝ, 0 < w →
          (∀ i : Fin H.eventCount,
            ∃ F : Set (H.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier
                  (H.coreEvent i).outputMetric univ +
                ENNReal.ofReal ((Nat.card (H.coreEvent i).transition.trace.tubes.Index : ℝ) * w) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.coreEvent i).incoming.terminalRegularOpen
                (H.coreEvent i).terminal.metric F) →
          ∃ (K : RetainedCoreHistory.{u})
            (A' : InitialIdentification P g K.toHistory) (q : CutoffParameters)
            (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i q)
            (hc : H.eventCount ≤ K.eventCount),
            K.horizon = B ∧ A.IsPrefixOf A' ∧
            (HistoryEventControl H → HistoryEventControl K) ∧
            (∀ t : ℝ, t ≤ H.horizon → q.delta t = p.delta t ∧
              q.neckRadius t = p.neckRadius t ∧ q.protectedRadius t = p.protectedRadius t) ∧
            K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
            (∀ i : Fin H.eventCount,
              HEq (records (Fin.castLE hc i)).nominalRadius (old i).nominalRadius ∧
              HEq (records (Fin.castLE hc i)).delta (old i).delta ∧
              HEq (records (Fin.castLE hc i)).order (old i).order ∧
              HEq (records (Fin.castLE hc i)).neck (old i).neck ∧
              HEq (records (Fin.castLE hc i)).static (old i).static) ∧
            ∀ i : Fin K.eventCount,
              ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
                    (K.coreEvent i).outputMetric univ +
                  ENNReal.ofReal
                    ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * min w v) ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
                  (K.coreEvent i).terminal.metric F := by
  classical
  obtain ⟨p₀, δbound, ρbound, v, hδ, hρ, hv, step⟩ :=
    exists_geometric_observation_step P g B hB
  obtain ⟨a, ha, hfixed, hlower⟩ :=
    exists_pos_inFixedHamiltonIveyRegion_and_scalar_lower_bound g
  refine ⟨p₀, δbound, ρbound, v, hδ, hρ, hv, ?_⟩
  intro H A p old hHB hold w hw hdebitOld
  let d := min w v
  have hd : 0 < d := lt_min hw hv
  let S : Set (RetainedCoreHistory.{u}) := {K | K.horizon ≤ B ∧
    ∃ (A' : InitialIdentification P g K.toHistory), A.IsPrefixOf A' ∧
    (HistoryEventControl H → HistoryEventControl K) ∧
    ∃ (q : CutoffParameters)
      (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i q)
      (hc : H.eventCount ≤ K.eventCount),
      (∀ t : ℝ, t ≤ H.horizon → q.delta t = p.delta t ∧
        q.neckRadius t = p.neckRadius t ∧ q.protectedRadius t = p.protectedRadius t) ∧
      K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
      (∀ i : Fin H.eventCount,
        HEq (records (Fin.castLE hc i)).nominalRadius (old i).nominalRadius ∧
        HEq (records (Fin.castLE hc i)).delta (old i).delta ∧
        HEq (records (Fin.castLE hc i)).order (old i).order ∧
        HEq (records (Fin.castLE hc i)).neck (old i).neck ∧
        HEq (records (Fin.castLE hc i)).static (old i).static) ∧
      ∀ i : Fin K.eventCount,
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * d) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F}
  have hH : H ∈ S := by
    refine ⟨hHB, A, InitialIdentification.IsPrefixOf.refl A, fun h => h,
      p, old, le_rfl, (fun _ _ => ⟨rfl, rfl, rfl⟩), hold, ?_, ?_⟩
    · exact fun i => ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    · intro i
      obtain ⟨F, hF, hvol⟩ := hdebitOld i
      refine ⟨F, hF, (add_le_add (le_refl _) (ENNReal.ofReal_le_ofReal ?_)).trans hvol⟩
      exact mul_le_mul_of_nonneg_left (min_le_left w v) (Nat.cast_nonneg _)
  have hprefix : ∀ K ∈ S, H.toHistory.IsPrefixOf K.toHistory := by
    rintro K ⟨_, A', hA', _⟩
    exact hA'.1
  let budget : ℝ := Nat.card (ConnectedComponents (H.stage 0).Carrier) +
    2 * (Real.exp ((3 / a) * B) *
      (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier
        (H.initialMetric 0) univ).toReal / d)
  have hcount : ∀ K ∈ S, K.eventCount ≤ ⌈budget⌉₊ := by
    intro K hK
    obtain ⟨hKB, A', hA', _, q, records, _, _, _, _, hdebit⟩ := hK
    obtain ⟨hfixedK, hlowerK⟩ := A'.fixedHamiltonIveyRegion_and_scalar_lower_bound hfixed hlower
    have hb := K.toHistory.eventCount_le_card_initial_add_volume_bound_of_fixedHamiltonIveyRegion
      records ha hfixedK hlowerK hd hKB hdebit
    rw [initial_card_add_volume_eq_of_isPrefixOf hA'.1 d (3 / a) B] at hb
    exact_mod_cast hb.trans (Nat.le_ceil budget)
  have hproduce : ∀ K ∈ S, K.horizon < B →
      ∀ (s : ℝ) (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s), s ≤ B →
        G.flow.metric (K.time (Fin.last K.eventCount)) =
          K.initialMetric (Fin.last K.eventCount) → G.SingularEndpoint →
        ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
          (E : RetainedCoreEvent (K.stage (Fin.last K.eventCount)) Q
            (K.time (Fin.last K.eventCount)) s)
          (hi : E.incoming.flow.metric (K.time (Fin.last K.eventCount)) =
            K.initialMetric (Fin.last K.eventCount)),
          E.incoming = G ∧ K.appendEvent E.incoming.lt E hi ∈ S := by
    intro K hK hKB s G hs hG hsing
    obtain ⟨_, A', hA', hcontrol, q, records, hc, hparameters, hclass, hOld, hdebit⟩ := hK
    obtain ⟨Q, E, hi, A'', q', _, records', hEG, _, hAA', _, _, _, _, hclass',
      hOld', _, _, _, _, _, hbfr, hdiscard, hdebitE⟩ :=
      step K A' q records hKB hclass s G hs hG hsing
    have hcontrolE : SurgeryEventControl E := ⟨hEG.symm ▸ hsing, hbfr, hdiscard⟩
    refine ⟨Q, E, hi, hEG, hs, A'', hA'.trans hAA',
      (fun hH => history_control_append K (hcontrol hH) E hi hcontrolE),
      q.spliceAfter q' K.horizon,
      records', hc.trans (Nat.le_succ _), ?_, hclass', ?_, ?_⟩
    · intro t ht
      have hsplice := q.spliceAfter_eval_of_le q' (ht.trans hA'.1.horizon_le)
      have hparam := hparameters t ht
      exact ⟨hsplice.1.trans hparam.1, hsplice.2.1.trans hparam.2.1,
        hsplice.2.2.trans hparam.2.2⟩
    · intro i
      have h₁ := hOld' (Fin.castLE hc i)
      have h₂ := hOld i
      exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
        h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.trans h₂.2.2.2.2⟩
    · apply K.appendEvent_compact_volume_debit E.incoming.lt E hi d hdebit
      obtain ⟨F, hF, hvol⟩ := hdebitE
      refine ⟨F, hF, (add_le_add (le_refl _) (ENNReal.ofReal_le_ofReal ?_)).trans hvol⟩
      exact mul_le_mul_of_nonneg_left (min_le_right w v) (Nat.cast_nonneg _)
  obtain ⟨J, hJ, heq | hclosed⟩ :=
    H.exists_closedSlab_extension_of_eventCount_bounded S hH hprefix
      (fun K hK => hK.1) hcount hproduce
  · obtain ⟨_, A', hA', hcontrol, q, records, hc, hparameters, hclass, hOld, hdebit⟩ := hJ
    exact ⟨J, A', q, records, hc, heq, hA', hcontrol, hparameters, hclass, hOld, hdebit⟩
  · obtain ⟨hJB, G, hG, _⟩ := hclosed
    obtain ⟨_, A', hA', hcontrol, q, records, hc, hparameters, hclass, hOld, hdebit⟩ := hJ
    obtain ⟨A'', hAA'⟩ := marked_closed_extension J A' hJB G hG
    refine ⟨J.extendHorizon B hJB G hG, A'', q,
      fun i => GeometricCutoffRecord.extendHorizon B hJB G hG (records i),
      hc, rfl, hA'.trans hAA',
      (fun hH => history_control_extend J (hcontrol hH) hJB G hG),
      hparameters, ?_, hOld, hdebit⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hclass
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem exists_geometric_observation_extension
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) (hB : 0 < B) :
    ∃ (p₀ : CutoffParameters) (δbound ρbound v : ℝ),
      0 < δbound ∧ 0 < ρbound ∧ 0 < v ∧
      ∀ (H : RetainedCoreHistory.{u})
        (A : InitialIdentification P g H.toHistory) (p : CutoffParameters)
        (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
        H.horizon ≤ B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound old →
        ∀ w : ℝ, 0 < w →
          (∀ i : Fin H.eventCount,
            ∃ F : Set (H.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier
                  (H.coreEvent i).outputMetric univ +
                ENNReal.ofReal ((Nat.card (H.coreEvent i).transition.trace.tubes.Index : ℝ) * w) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.coreEvent i).incoming.terminalRegularOpen
                (H.coreEvent i).terminal.metric F) →
          ∃ (K : RetainedCoreHistory.{u})
            (A' : InitialIdentification P g K.toHistory) (q : CutoffParameters)
            (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i q)
            (hc : H.eventCount ≤ K.eventCount),
            K.horizon = B ∧ A.IsPrefixOf A' ∧
            K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
            (∀ i : Fin H.eventCount,
              HEq (records (Fin.castLE hc i)).nominalRadius (old i).nominalRadius ∧
              HEq (records (Fin.castLE hc i)).delta (old i).delta ∧
              HEq (records (Fin.castLE hc i)).order (old i).order ∧
              HEq (records (Fin.castLE hc i)).neck (old i).neck ∧
              HEq (records (Fin.castLE hc i)).static (old i).static) ∧
            ∀ i : Fin K.eventCount,
              ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
                    (K.coreEvent i).outputMetric univ +
                  ENNReal.ofReal
                    ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * min w v) ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
                  (K.coreEvent i).terminal.metric F := by
  obtain ⟨p₀, δbound, ρbound, v, hδ, hρ, hv, extend⟩ :=
    exists_geometric_observation_extension_preserving_control P g B hB
  refine ⟨p₀, δbound, ρbound, v, hδ, hρ, hv, ?_⟩
  intro H A p old hHB hold w hw hdebitOld
  obtain ⟨K, A', q, records, hc, hKB, hA, _, _, hclass, hOld, hdebit⟩ :=
    extend H A p old hHB hold w hw hdebitOld
  exact ⟨K, A', q, records, hc, hKB, hA, hclass, hOld, hdebit⟩

end DifferentialGeometry.RicciFlow.Surgery

end
