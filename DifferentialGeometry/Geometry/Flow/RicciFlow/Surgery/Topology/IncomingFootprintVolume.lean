module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Analysis.TimeInterval
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceLocalChart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorChartMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep
public import DifferentialGeometry.Geometry.Measure.BallComparison
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Neck.NeckCurvatureNorm
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs

public section

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (rmNormSq_incomingFootprint_slab rmNormSq_incomingFootprint_last rmNormSq_incomingFootprint_slab_before)

private theorem stage_norm_transport {H : EventData.ObservedHistory.{u}}
    {first last j k : Fin (H.eventCount + 1)} {hle : first ≤ last}
    {x : (H.stage last).Carrier} (A : BackwardPointTrace H first last hle x)
    (hjk : j = k) (hj : first ≤ j) (hjl : j ≤ last)
    (hk : first ≤ k) (hkl : k ≤ last) (g : (l : Fin (H.eventCount + 1)) → (H.stage l).Metric) :
    normSq0S (g j) (A.point j hj hjl) 4 (metricRm04At (g j) (A.point j hj hjl)) =
      normSq0S (g k) (A.point k hk hkl) 4 (metricRm04At (g k) (A.point k hk hkl)) := by
  subst k
  rfl

private theorem rm_bound_of_metric_point_eq
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g h : P.Metric} {x y : P.Carrier} {r : ℝ}
    (hgh : g = h) (hxy : x = y)
    (hb : r ^ 4 * normSq0S h y 4 (metricRm04At h y) ≤ 1) :
    r ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1 := by
  subst h
  subst y
  exact hb

private theorem test_of_stage_index
    (A : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) A.horizon)
    (last : Fin (A.eventCount + 1)) (hlast : A.activeStage t = last)
    (p : (A.stage last).Carrier) {r : ℝ} (hr : 0 < r)
    (a : Icc (0 : ℝ) A.horizon) (hat : a ≤ t) (ha : (a : ℝ) = (t : ℝ) - r ^ 2)
    (first : Fin (A.eventCount + 1)) (hfirst : first ≤ A.activeStage a)
    (hf : first ≤ last)
    (htrace : ∀ x ∈ riemannianBallOf (A.stageMetric last t) p r,
      ∃ B : BackwardPointTrace A first last hf x,
        (∀ (v : Icc (0 : ℝ) A.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          r ^ 4 * normSq0S (A.stageMetric (A.activeStage v) v)
            (B.point (A.activeStage v) (hfirst.trans (A.activeStage_mono hav))
              ((A.activeStage_mono hvt).trans hlast.le)) 4
            (metricRm04At (A.stageMetric (A.activeStage v) v)
              (B.point (A.activeStage v) (hfirst.trans (A.activeStage_mono hav))
                ((A.activeStage_mono hvt).trans hlast.le))) ≤ 1) ∧
        ∀ (j : Fin A.eventCount) (hj : A.activeStage a ≤ j.castSucc) (hjl : j.succ ≤ last),
          let y : (A.event j).incoming.terminalRegularOpen :=
            ⟨B.point j.castSucc (hfirst.trans hj) (j.castSucc_lt_succ.le.trans hjl),
              (B.crossing j (hfirst.trans hj) hjl).mem_terminalRegularRegion (A.event j)⟩;
          r ^ 4 * normSq0S (A.event j).terminal.metric y 4
            (metricRm04At (A.event j).terminal.metric y) ≤ 1) :
    ∃ p' : (A.stageAt t).Carrier, HEq p' p ∧ A.isParabolicallyRmControlledBall t p' r := by
  subst last
  refine ⟨p, HEq.rfl, hr, a, hat, ha, ?_⟩
  intro x hx
  obtain ⟨B, hobs, hseam⟩ := htrace x hx
  refine ⟨B.restrictFirst hfirst (A.activeStage_mono hat),?_,?_⟩
  · intro v hav hvt
    exact hobs v hav hvt
  · intro j hj hjl
    exact hseam j hj hjl

theorem RetainedCoreHistory.isParabolicallyRmControlledBall_extendHorizon_of_incomingFootprint
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (first : Fin (H.eventCount + 1))
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount) (Fin.le_last first)
          j hf (Fin.le_last _) v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) (Fin.le_last first) G)).restrictOpen
              (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K))
    (hlast : ∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
      gflow v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
        (Fin.le_last first) G L v).restrictOpen
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K))
    {t r : ℝ} (ht : H.horizon < t) (hts : t < s) (hr : 0 < r)
    (hroom : H.time first ≤ t - r ^ 2)
    (p : (H.stage (Fin.last H.eventCount)).Carrier)
    (U : Set (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) (Fin.le_last first) G K))
    (hball : riemannianBallOf (G.flow.metric t) p r ⊆
      (fun z => (H.toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last H.eventCount)
        (Fin.le_last first) G K z).val) '' U)
    (hbound : ∀ v ∈ Icc (t - r ^ 2) t, ∀ z ∈ U,
      r ^ 4 * normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ 1) :
    let htstart := H.time_le_horizon.trans_lt ht;
    let A := H.extendHorizon t ht.le (G.closedPrefix t htstart hts) hinit;
    let time : Icc (0 : ℝ) A.horizon := ⟨t,H.horizon_nonneg.trans ht.le,le_rfl⟩;
    ∃ p' : (A.toHistory.stageAt time).Carrier, HEq p' p ∧
      A.toHistory.isParabolicallyRmControlledBall time p' r := by
  intro htstart A time
  have hactive : A.toHistory.activeStage time = Fin.last H.eventCount :=
    A.toHistory.activeStage_at_horizon
  let a : Icc (0 : ℝ) A.horizon := ⟨t - r ^ 2,
    (H.toHistory.time_nonneg first).trans hroom, sub_le_self _ (sq_nonneg r)⟩
  have hat : a ≤ time := sub_le_self _ (sq_nonneg r)
  have hfirst : first ≤ A.toHistory.activeStage a := A.toHistory.le_activeStage a first hroom
  have hmetric (v : ℝ) : A.toHistory.stageMetric (Fin.last H.eventCount) v = G.flow.metric v := by
    exact A.toHistory.stageMetric_last_of_lt (h := htstart) v
  apply test_of_stage_index A.toHistory time (Fin.last H.eventCount) hactive p hr a hat rfl first hfirst
    (Fin.le_last first)
  intro x hx
  change x ∈ riemannianBallOf (A.toHistory.stageMetric (Fin.last H.eventCount) t) p r at hx
  obtain ⟨z,hz,rfl⟩ := hball (hmetric t ▸ hx)
  let B₀ : BackwardPointTrace H.toHistory first (Fin.last H.eventCount) (Fin.le_last first)
      (H.toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last H.eventCount)
        (Fin.le_last first) G K z).val := Classical.choice z.val.val.property
  let B : BackwardPointTrace A.toHistory first (Fin.last H.eventCount) (Fin.le_last first)
      (H.toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last H.eventCount)
        (Fin.le_last first) G K z).val :=
    { point := B₀.point, endpoint_eq := B₀.endpoint_eq, crossing := B₀.crossing }
  refine ⟨B, ?_, ?_⟩
  · intro v hav hvt
    have hfv : first ≤ A.toHistory.activeStage v := hfirst.trans (A.toHistory.activeStage_mono hav)
    have hvl : A.toHistory.activeStage v ≤ Fin.last H.eventCount := Fin.le_last _
    have hvs : (v : ℝ) < s := (show (v : ℝ) ≤ t from hvt).trans_lt hts
    have hb := hbound v ⟨hav,hvt⟩ z hz
    by_cases he : A.toHistory.activeStage v = Fin.last H.eventCount
    · have hvlast : H.time (Fin.last H.eventCount) ≤ (v : ℝ) := by
        rw [← he]
        exact A.toHistory.activeStage_time_le v
      have hb := hlast v ⟨hvlast,hvs.le⟩ ▸ hb
      rw [EventData.ObservedHistory.rmNormSq_incomingFootprint_last H.toHistory first (Fin.last H.eventCount)
          (Fin.le_last first) G L K,
        L.extendedMetric_before hvs,
        Geometry.Neck.rmNormSq_restrictOpen] at hb
      refine (congrArg (fun q : ℝ => r ^ 4 * q)
        (stage_norm_transport B he hfv hvl (Fin.le_last first) le_rfl
          (fun j => A.toHistory.stageMetric j v))).le.trans ?_
      exact rm_bound_of_metric_point_eq (P := H.stage (Fin.last H.eventCount))
        (hmetric v) B.endpoint_eq hb
    · have hlt : (A.toHistory.activeStage v).val < H.eventCount := by
        have hh := (A.toHistory.activeStage v).isLt
        have hn : (A.toHistory.activeStage v).val ≠ H.eventCount := fun h => he (Fin.ext h)
        omega
      let j : Fin H.eventCount := ⟨(A.toHistory.activeStage v).val,hlt⟩
      have hj : j.castSucc = A.toHistory.activeStage v := rfl
      have hfj : first ≤ j.castSucc := hfv
      have hvj : (v : ℝ) ∈ Ico (H.time j.castSucc) (H.time j.succ) :=
        ⟨A.toHistory.activeStage_time_le v,A.toHistory.activeStage_before_next v j.isLt⟩
      rw [EventData.ObservedHistory.rmNormSq_incomingFootprint_slab_before H.toHistory first (Fin.last H.eventCount)
        (Fin.le_last first) G K gflow j hfj (Fin.le_last _) v hvj.2
          (hslabs j hfj v ⟨hvj.1,hvj.2.le⟩) z B₀] at hb
      refine (congrArg (fun q : ℝ => r ^ 4 * q)
        (stage_norm_transport B hj.symm hfv hvl hfj
          (by simpa only [hj] using hvl) (fun k => A.toHistory.stageMetric k v))).le.trans ?_
      have hmetricj : A.toHistory.stageMetric j.castSucc v =
          H.toHistory.stageMetric j.castSucc v := by
        exact (EventData.ObservedHistory.stageMetric_castSucc_apply (H := A.toHistory) j v).trans
          (EventData.ObservedHistory.stageMetric_castSucc_apply (H := H.toHistory) j v).symm
      exact rm_bound_of_metric_point_eq (P := H.stage j.castSucc) hmetricj rfl hb
  · intro j hj hjl y
    let jH : Fin H.eventCount := ⟨j.val, j.isLt⟩
    have hjcast : jH.castSucc = j.castSucc := by
      apply Fin.ext
      rfl
    have hfj : first ≤ j.castSucc := hfirst.trans hj
    have hfjH : first ≤ jH.castSucc := hjcast ▸ hfj
    have hcross := (A.toHistory.crossed_event_iff_mem_Ioc a time j).mp
      ⟨hj, by simpa only [hactive] using hjl⟩
    have hb := hbound (H.time jH.succ) ⟨hcross.1.le, hcross.2⟩ z hz
    have hb := hslabs jH hfjH (H.time jH.succ)
      ⟨(H.time_strictMono jH.castSucc_lt_succ).le, le_rfl⟩ ▸ hb
    rw [EventData.ObservedHistory.rmNormSq_incomingFootprint_slab H.toHistory first (Fin.last H.eventCount)
        (Fin.le_last first) G K,
      (H.toHistory.event jH).terminal.extendedMetric_terminal] at hb
    have hy : H.toHistory.backwardSurvivorTerminalMap first (Fin.last H.eventCount)
        (Fin.le_last first) jH hfjH (Fin.le_last _) z.val.val = y := by
      apply Subtype.ext
      exact H.toHistory.backwardSurvivorMap_eq_point first (Fin.last H.eventCount)
        (Fin.le_last first) jH.castSucc hfjH (Fin.le_last _) z.val.val B₀
    change r ^ 4 * normSq0S (H.coreEvent jH).toMetricCutCapEvent.terminal.metric y 4
      (metricRm04At (H.coreEvent jH).toMetricCutCapEvent.terminal.metric y) ≤ 1
    exact hy ▸ hb

open DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric (eventually_ball_subset_compact_terminal_ball)

private theorem RetainedCoreHistory.eventually_incomingFootprint_ball_subset_and_curvature_bound
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric) (hs : H.horizon < s)
    (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
        (Fin.le_last first) G K))
    (p : G.terminalRegularOpen) {r : ℝ} (c : ℝ)
    (hcompact : IsCompact (riemannianClosedBallOf L.metric p r))
    (hfirst : H.time first ≤ c) (hroom : c ≤ s - r ^ 2)
    (U : Set (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K))
    (hcapture : riemannianBallOf L.metric p r ⊆
      H.toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last H.eventCount)
        (Fin.le_last first) G K '' U)
    (hbound : ∀ v ∈ Ico c s, ∀ z ∈ U,
      r ^ 4 * normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) :
    ∀ᶠ t in 𝓝[<] s,
      H.horizon < t ∧ t < s ∧ H.time first ≤ t - ρ ^ 2 ∧
      riemannianBallOf (G.flow.metric t) p.val ρ ⊆
        (fun z => (H.toHistory.backwardSurvivorIncomingFootprintMap first
          (Fin.last H.eventCount) (Fin.le_last first) G K z).val) '' U ∧
      ∀ v ∈ Icc (t - ρ ^ 2) t, ∀ z ∈ U,
        ρ ^ 4 * normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ 1 := by
  have hr : 0 < r := hρ.trans hρr
  obtain ⟨R, hρR, hRr⟩ := exists_between hρr
  have hclosedR : IsClosed (riemannianClosedBallOf L.metric p R) :=
    isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist L.metric p)
      continuous_const
  have hcompactR : IsCompact (riemannianClosedBallOf L.metric p R) :=
    hcompact.of_isClosed_subset hclosedR (riemannianClosedBallOf_mono L.metric p hRr.le)
  have htime : c + ρ ^ 2 < s := by
    have hsq : ρ ^ 2 < r ^ 2 := by nlinarith
    linarith
  filter_upwards [Ioo_mem_nhdsLT hs, Ioo_mem_nhdsLT htime,
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.eventually_ball_subset_compact_terminal_ball
      L p hρ hρR hcompactR] with t ht htroom htball
  have hroom' : H.time first ≤ t - ρ ^ 2 := by linarith [htroom.1]
  refine ⟨ht.1, ht.2, hroom', ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := htball hx
    have hy' : y ∈ riemannianBallOf L.metric p r := by
      exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hRr)
    obtain ⟨z, hz, hzy⟩ := hcapture hy'
    exact ⟨z, hz, congrArg Subtype.val hzy⟩
  · intro v hv z hz
    have hcv : c ≤ v := by linarith [htroom.1, hv.1]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hρr.le 4)
      (normSq0S_nonneg _ _ _ _)).trans
        (hbound v ⟨hcv, hv.2.trans_lt ht.2⟩ z hz)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem volume_ball_eq_of_activeStage_eq
    (A : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) A.horizon)
    (last : Fin (A.eventCount + 1)) (hlast : A.activeStage t = last)
    (p : (A.stageAt t).Carrier) (q : (A.stage last).Carrier) (hpq : HEq p q) (r : ℝ) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.stageAt t).Carrier
        (A.stageMetric (A.activeStage t) t)
        (riemannianBallOf (A.stageMetric (A.activeStage t) t) p r) =
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.stage last).Carrier
        (A.stageMetric last t) (riemannianBallOf (A.stageMetric last t) q r) := by
  subst last
  have hpq' : p = q := eq_of_heq hpq
  subst q
  rfl

theorem RetainedCoreHistory.terminal_volume_ball_ge_of_tested_incomingFootprint
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (hs : H.horizon < s)
    (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
        (Fin.le_last first) G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount)
          (Fin.le_last first) j hf (Fin.le_last _) v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount)
              (Fin.le_last first) G)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
                  (Fin.le_last first) G K))
    (hlast : ∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
      gflow v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
        (Fin.le_last first) G L v).restrictOpen
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
            (Fin.le_last first) G K))
    (p : G.terminalRegularOpen) {r κ σ : ℝ} (hr : 0 < r) (hrσ : r ≤ σ)
    (c : ℝ) (hcompact : IsCompact (riemannianClosedBallOf L.metric p r))
    (hfirst : H.time first ≤ c) (hroom : c ≤ s - r ^ 2)
    (U : Set (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K))
    (hcapture : riemannianBallOf L.metric p r ⊆
      H.toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last H.eventCount)
        (Fin.le_last first) G K '' U)
    (hbound : ∀ v ∈ Ico c s, ∀ z ∈ U,
      r ^ 4 * normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ 1)
    (htested : ∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let A := H.extendHorizon t ht.le
        (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit;
      let time : Icc (0 : ℝ) A.horizon := ⟨t, H.horizon_nonneg.trans ht.le, le_rfl⟩;
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) :
    ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric
        (riemannianBallOf L.metric p r) := by
  apply L.volume_ball_ge_of_eventually_volume_ball_ge p hr hcompact
  intro ρ hρ hρr
  filter_upwards [H.eventually_incomingFootprint_ball_subset_and_curvature_bound G L hs first K
    gflow p c hcompact hfirst hroom U hcapture hbound hρ hρr] with t ht
  obtain ⟨ht, hts, hroomt, hballt, hboundt⟩ := ht
  let A := H.extendHorizon t ht.le
    (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit
  let time : Icc (0 : ℝ) A.horizon := ⟨t, H.horizon_nonneg.trans ht.le, le_rfl⟩
  obtain ⟨q, hqp, htest⟩ :=
    H.isParabolicallyRmControlledBall_extendHorizon_of_incomingFootprint G L hinit first K
      gflow hslabs hlast ht hts hρ hroomt p.val U hballt hboundt
  have hvol := htested t ht hts q ρ hρ (hρr.le.trans hrσ) htest
  have hactive : A.toHistory.activeStage time = Fin.last H.eventCount :=
    A.toHistory.activeStage_at_horizon
  have hvolume := volume_ball_eq_of_activeStage_eq A.toHistory time (Fin.last H.eventCount)
    hactive q p.val hqp ρ
  have hmetric : A.toHistory.stageMetric (Fin.last H.eventCount) t = G.flow.metric t :=
    A.toHistory.stageMetric_last_of_lt (h := H.time_le_horizon.trans_lt ht) t
  change ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
      (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
      (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ) at hvol
  rw [hvolume] at hvol
  change ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stage (Fin.last H.eventCount)).Carrier
      (A.toHistory.stageMetric (Fin.last H.eventCount) t)
      (riemannianBallOf (A.toHistory.stageMetric (Fin.last H.eventCount) t) p.val ρ) at hvol
  rwa [hmetric] at hvol

theorem RetainedCoreHistory.terminal_volume_ball_ge_of_tested_incomingFootprint_flow_ball
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (hs : H.horizon < s)
    (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
    {c : ℝ} (hfirst : H.time first ≤ c) (hcs : c ≤ s)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
        (Fin.le_last first) G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        S.metric v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount)
          (Fin.le_last first) j hf (Fin.le_last _) v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount)
              (Fin.le_last first) G)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
                  (Fin.le_last first) G K))
    (hlast : ∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
      S.metric v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
        (Fin.le_last first) G L v).restrictOpen
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
            (Fin.le_last first) G K))
    (p : G.terminalRegularOpen)
    (B : Noncollapsing.FlowMetricBall (D := (Analysis.TimeInterval.RealTimeInterval.closed c s hcs)) S ⟨s, hcs, le_rfl⟩)
    (hB : B.IsParabolicallyRmControlled)
    (hcompact : IsCompact (riemannianClosedBallOf L.metric p B.radius))
    (himage : H.toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last H.eventCount)
      (Fin.le_last first) G K '' B.set = riemannianBallOf L.metric p B.radius)
    {κ σ : ℝ} (hrσ : B.radius ≤ σ)
    (htested : ∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let A := H.extendHorizon t ht.le
        (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit;
      let time : Icc (0 : ℝ) A.horizon := ⟨t, H.horizon_nonneg.trans ht.le, le_rfl⟩;
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) :
    ENNReal.ofReal κ * ENNReal.ofReal B.radius ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric
        (riemannianBallOf L.metric p B.radius) := by
  have hstart : c ≤ s - B.radius ^ 2 :=
    (hB.1 ⟨le_rfl, sub_le_self s (sq_nonneg B.radius)⟩).1
  apply H.terminal_volume_ball_ge_of_tested_incomingFootprint G L hinit hs first K
    S.metric hslabs hlast p B.radius_pos hrσ (s - B.radius ^ 2) hcompact
    (hfirst.trans hstart) le_rfl B.set himage.ge
  · intro v hv z hz
    exact hB.2 v ⟨hv.1, hv.2.le⟩ z hz
  · exact htested

theorem RetainedCoreHistory.normalized_terminal_volume_ball_ge_of_tested_incomingFootprint_flow_ball
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (hs : H.horizon < s)
    (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
    {c : ℝ} (hfirst : H.time first ≤ c) (hcs : c ≤ s)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
        (Fin.le_last first) G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        S.metric v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount)
          (Fin.le_last first) j hf (Fin.le_last _) v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount)
              (Fin.le_last first) G)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
                  (Fin.le_last first) G K))
    (hlast : ∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
      S.metric v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
        (Fin.le_last first) G L v).restrictOpen
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
            (Fin.le_last first) G K))
    (x p : G.terminalRegularOpen)
    {Q r a R : ℝ} (hQ : 0 < Q) (hr : 0 ≤ r) (hra : r + a ≤ R)
    (B : Noncollapsing.FlowMetricBall (D := (Analysis.TimeInterval.RealTimeInterval.closed c s hcs)) S ⟨s, hcs, le_rfl⟩)
    (hB : B.IsParabolicallyRmControlled)
    (hradius : B.radius = a / Real.sqrt Q)
    (hcompact : IsCompact (riemannianClosedBallOf (scaleMetric Q hQ L.metric) x R))
    (hp : p ∈ riemannianClosedBallOf (scaleMetric Q hQ L.metric) x r)
    (himage : H.toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last H.eventCount)
      (Fin.le_last first) G K '' B.set = riemannianBallOf L.metric p B.radius)
    {κ σ : ℝ} (hrσ : B.radius ≤ σ)
    (htested : ∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let A := H.extendHorizon t ht.le
        (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit;
      let time : Icc (0 : ℝ) A.horizon := ⟨t, H.horizon_nonneg.trans ht.le, le_rfl⟩;
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) :
    ENNReal.ofReal (κ * a ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen (scaleMetric Q hQ L.metric)
        (riemannianBallOf (scaleMetric Q hQ L.metric) p a) := by
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hscale : Real.sqrt Q * B.radius = a := by
    rw [hradius]
    field_simp
  have ha : 0 < a := hscale ▸ mul_pos hsqrt B.radius_pos
  have hsmall : IsCompact
      (riemannianClosedBallOf (scaleMetric Q hQ L.metric) p a) :=
    hcompact.of_isClosed_subset
      (isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist
        (scaleMetric Q hQ L.metric) p) continuous_const)
      (riemannianClosedBallOf_subset_of_add_radius_le (scaleMetric Q hQ L.metric)
        hr ha.le hra hp)
  have hphysical : IsCompact (riemannianClosedBallOf L.metric p B.radius) := by
    rw [← riemannianClosedBallOf_scaleMetric Q hQ, hscale]
    exact hsmall
  have hv := H.terminal_volume_ball_ge_of_tested_incomingFootprint_flow_ball G L hinit hs
    first K hfirst hcs S hslabs hlast p B hB hphysical himage hrσ htested
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hscaled :=
    (DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff
      L.metric Q hQ p B.radius (ENNReal.ofReal κ)).mpr (by simpa only [hdim] using hv)
  rw [hscale, hdim] at hscaled
  simpa only [ENNReal.ofReal_mul' (pow_nonneg ha.le 3), ENNReal.ofReal_pow ha.le] using hscaled


end DifferentialGeometry.RicciFlow.Surgery.Topology
