module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsingPresentation.Basic
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsingPresentation.Basic

public section

set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology (regularCrossing_iff_of_samePresentation)
open DifferentialGeometry.RicciFlow.Surgery.Topology
  (terminal_curvature_normSq_eq_of_samePresentation)

private theorem regularCrossing_iff_of_samePresentation_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (R : E.SamePresentation F)
    {p : P.Carrier} {q : Q.Carrier} {p' : P'.Carrier} {q' : Q'.Carrier}
    (hp : HEq p p') (hq : HEq q q') :
    E.RegularCrossing p q ↔ F.RegularCrossing p' q' := by
  cases R.incomingStage_eq
  cases R.outgoingStage_eq
  cases R.leftTime_eq
  cases R.eventTime_eq
  have hpp : p = p' := eq_of_heq hp
  subst p'
  have hqq : q = q' := eq_of_heq hq
  subst q'
  exact regularCrossing_iff_of_samePresentation R p q

private theorem controlled_ball_of_samePresentation
    {H K : EventData.ObservedHistory.{u}} (R : H.SamePresentation K)
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
    (q : (K.stageAt ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩).Carrier)
    (hpq : HEq q p) (r : ℝ)
    (hball : K.isParabolicallyRmControlledBall
      ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩ q r) :
    H.isParabolicallyRmControlledBall t p r := by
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
  have hqp : q = p := eq_of_heq hpq
  subst q
  let L : EventData.ObservedHistory.{u} :=
    ⟨T, hT, n, times, htimes, hzero, hlast, stages, initialH,
      eventsH, hinitialH, houtputH, finalH, hfinalH⟩
  let K : EventData.ObservedHistory.{u} :=
    ⟨T, hT', n, times, htimes', hzero', hlast', stages, initialK,
      eventsK, hinitialK, houtputK, finalK, hfinalK⟩
  change L.SamePresentation K at R
  change K.isParabolicallyRmControlledBall t p r at hball
  change L.isParabolicallyRmControlledBall t p r
  have hmetric (j : Fin (n + 1)) (v : ℝ) (hv : v ∈ L.stageDomain j) :
      L.stageMetric j v = K.stageMetric j v :=
    eq_of_heq (R.metric_heq j v hv)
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
  · intro v hav hvt
    change r ^ 4 * normSq0S (L.stageMetric (L.activeStage v) v)
      (A.point (L.activeStage v) (L.activeStage_mono hav) (L.activeStage_mono hvt)) 4
      (metricRm04At (L.stageMetric (L.activeStage v) v)
        (A.point (L.activeStage v) (L.activeStage_mono hav) (L.activeStage_mono hvt))) ≤ 1
    rw [hmetric (L.activeStage v) v (L.activeStage_mem v)]
    exact hA.1 v hav hvt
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

theorem isParabolicallyRmControlledBall_iff_of_samePresentation
    {H K : EventData.ObservedHistory.{u}} (R : H.SamePresentation K)
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
    (q : (K.stageAt ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩).Carrier)
    (hpq : HEq q p) (r : ℝ) :
    K.isParabolicallyRmControlledBall
      ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩ q r ↔
      H.isParabolicallyRmControlledBall t p r := by
  constructor
  · exact controlled_ball_of_samePresentation R t p q hpq r
  · exact controlled_ball_of_samePresentation R.symm
      ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩ q p hpq.symm r

end DifferentialGeometry.RicciFlow.Surgery
