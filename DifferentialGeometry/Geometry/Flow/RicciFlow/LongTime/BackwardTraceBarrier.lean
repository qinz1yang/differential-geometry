module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapScalarExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryPathAlgebra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization

public section

section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem regularCrossing_of_budget {H : EventData.ObservedHistory.{u}} {j : Fin H.eventCount}
    {p : CutoffParameters} (R : GeometricCutoffRecord H j p) {C₀ B r : ℝ} (hC₀ : 0 < C₀)
    (hr : 0 < r) (hbud : 4 * B < C₀ ^ 2)
    (hscale : ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      (R.static b).neck.scale / 2 ≤
        metricScalarAt (R.static b).witness.metric ((R.static b).witness.cap z))
    (hrc : p.recenterConstant * p.delta (H.time j.succ) ≤ 1 / 2)
    (hnom : ∀ h, C₀ * R.nominalRadius h ≤ r)
    (q : (H.stage j.succ).Carrier)
    (hq : metricScalarAt (H.event j).outputMetric q ≤ B / r ^ 2) :
    ∃ p' : (H.stage j.castSucc).Carrier, (H.event j).RegularCrossing p' q := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hlt : B / r ^ 2 < C₀ ^ 2 / (4 * r ^ 2) := by
    rw [div_lt_div_iff₀ hr2 (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hbud) hr2]
  exact exists_regularCrossing_of_scalar_lt R hC₀ hr hscale hrc hnom q (lt_of_le_of_lt hq hlt)

theorem ball_subset_interior_range {H : EventData.ObservedHistory.{u}} {j : Fin H.eventCount}
    {p : CutoffParameters} (R : GeometricCutoffRecord H j p) {C₀ B r : ℝ} (hC₀ : 0 < C₀)
    (hr : 0 < r) (hbud : 4 * B < C₀ ^ 2)
    (hscale : ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      (R.static b).neck.scale / 2 ≤
        metricScalarAt (R.static b).witness.metric ((R.static b).witness.cap z))
    (hrc : p.recenterConstant * p.delta (H.time j.succ) ≤ 1 / 2)
    (hnom : ∀ h, C₀ * R.nominalRadius h ≤ r)
    (c : (H.stage j.succ).Carrier) {ρ : ℝ}
    (hball : ∀ q ∈ riemannianBallOf (H.event j).outputMetric c ρ,
      metricScalarAt (H.event j).outputMetric q ≤ B / r ^ 2) :
    riemannianBallOf (H.event j).outputMetric c ρ ⊆ interior (range (H.event j).oldOutput) := by
  apply interior_maximal _ (Geometry.Metric.isOpen_riemannianBallOf _ c ρ)
  intro q hq
  obtain ⟨p', hcross⟩ := regularCrossing_of_budget R hC₀ hr hbud hscale hrc hnom q (hball q hq)
  obtain ⟨x, -, -, hx⟩ := hcross
  exact ⟨x, hx⟩

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem strip_barrier (H : EventData.ObservedHistory.{u}) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i p)
    {B C₀ r ρ : ℝ} (hC₀ : 0 < C₀) (hr : 0 < r) (hbud : 4 * B < C₀ ^ 2)
    (hscale : ∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((records i).static b).neck.scale / 2 ≤
        metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    {a' ae a : Icc (0 : ℝ) H.horizon} (ha'e : a' ≤ ae) (hea : ae ≤ a)
    (hrc : ∀ i : Fin H.eventCount, H.time i.succ ∈ Icc (ae : ℝ) a →
      p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hnom : ∀ i : Fin H.eventCount, H.time i.succ ∈ Icc (ae : ℝ) a →
      ∀ h, C₀ * (records i).nominalRadius h ≤ r)
    {y : (H.stageAt a).Carrier}
    (Y : BackwardPointTrace H (H.activeStage a') (H.activeStage a)
      (H.activeStage_mono (ha'e.trans hea)) y)
    (hBig : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a' ≤ w) (hwa : w ≤ a),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
          (Y.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hwa)) ρ,
        metricScalarAt (H.stageMetric (H.activeStage w) w) q ≤ B / r ^ 2) :
    ∀ (i : Fin H.eventCount) (hf : H.activeStage ae ≤ i.castSucc)
      (hl : i.succ ≤ H.activeStage a) (U : Set (H.stage i.succ).Carrier),
      U ⊆ riemannianBallOf (H.event i).outputMetric
        (Y.point i.succ ((H.activeStage_mono ha'e).trans (hf.trans i.castSucc_lt_succ.le)) hl) ρ →
      U ⊆ interior (range (H.event i).oldOutput) := by
  intro i hf hl U hU
  let e : Icc (0 : ℝ) H.horizon := ⟨H.time i.succ, H.time_nonneg _, H.time_le_horizon_at _⟩
  have hae : ae ≤ e :=
    (time_lt_of_activeStage_lt H ae i.succ (hf.trans_lt i.castSucc_lt_succ)).le
  have het : e ≤ a := (H.time_strictMono.monotone hl).trans (H.activeStage_time_le a)
  have hej : H.activeStage e = i.succ := H.activeStage_at_time i.succ
  have hwin : H.time i.succ ∈ Icc (ae : ℝ) a := ⟨hae, het⟩
  have key : ∀ (j : Fin (H.eventCount + 1)) (hj : H.activeStage e = j)
      (h1 : H.activeStage a' ≤ j) (h2 : j ≤ H.activeStage a),
      ∀ q ∈ riemannianBallOf (H.stageMetric j e) (Y.point j h1 h2) ρ,
        metricScalarAt (H.stageMetric j e) q ≤ B / r ^ 2 := by
    intro j hj h1 h2
    subst hj
    exact hBig e (ha'e.trans hae) het
  have hball := key i.succ hej
    ((H.activeStage_mono ha'e).trans (hf.trans i.castSucc_lt_succ.le)) hl
  have hmetricE : H.stageMetric i.succ e = (H.event i).outputMetric :=
    (H.stageMetric_initial i.succ).trans (H.event_output i).symm
  rw [hmetricE] at hball
  exact hU.trans (ball_subset_interior_range (records i) hC₀ hr hbud (hscale i) (hrc i hwin)
    (hnom i hwin) _ hball)

theorem strip_hbar (H : EventData.ObservedHistory.{u}) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i p)
    {B C₀ r ρ : ℝ} (hC₀ : 0 < C₀) (hr : 0 < r) (hbud : 4 * B < C₀ ^ 2)
    (hscale : ∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((records i).static b).neck.scale / 2 ≤
        metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    {a' ae a : Icc (0 : ℝ) H.horizon} (ha'e : a' ≤ ae) (hea : ae ≤ a)
    (hrc : ∀ i : Fin H.eventCount, H.time i.succ ∈ Icc (ae : ℝ) a →
      p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hnom : ∀ i : Fin H.eventCount, H.time i.succ ∈ Icc (ae : ℝ) a →
      ∀ h, C₀ * (records i).nominalRadius h ≤ r)
    {y : (H.stageAt a).Carrier}
    (Y : BackwardPointTrace H (H.activeStage a') (H.activeStage a)
      (H.activeStage_mono (ha'e.trans hea)) y)
    (hBig : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a' ≤ w) (hwa : w ≤ a),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage w) w)
          (Y.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hwa)) ρ,
        metricScalarAt (H.stageMetric (H.activeStage w) w) q ≤ B / r ^ 2)
    {r' K : ℝ} (h20 : 20 * r' ≤ ρ) :
    ∀ (i : Fin H.eventCount) (hf : H.activeStage ae ≤ i.castSucc)
        (hl : i.succ ≤ H.activeStage a) (U : Set (H.stage i.succ).Carrier),
      U ⊆ riemannianBallOf (H.event i).outputMetric
        ((Y.restrictFirst (H.activeStage_mono ha'e) (H.activeStage_mono hea)).point i.succ
          (hf.trans i.castSucc_lt_succ.le) hl) (20 * r') → IsPreconnected U →
      (∀ y ∈ U, metricScalarAt (H.event i).outputMetric y ≤ (9 * K) / r' ^ 2) →
      ∀ (x : (H.event i).incoming.terminalRegularOpen) (y : (H.stage i.succ).Carrier),
        y ∈ U → (H.event i).RegularCrossing x.val y →
          U ⊆ interior (range (H.event i).oldOutput) := by
  intro i hf hl U hU _ _ _ _ _ _
  exact strip_barrier H records hC₀ hr hbud hscale ha'e hea hrc hnom Y hBig i hf hl U
    (hU.trans fun q hq => lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal h20))

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem strip_barrier_slice (Hp : AnalyticSurgeryProfile F δ)
    (hscale : ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((Hp.records n i).static b).neck.scale / 2 ≤
        metricScalarAt ((Hp.records n i).static b).witness.metric
          (((Hp.records n i).static b).witness.cap z))
    {Trc : ℝ}
    (hrc : ∀ n (i : Fin (F.tower.history n).eventCount),
      Trc ≤ (F.tower.history n).toHistory.time i.succ →
      Hp.parameters.recenterConstant *
        Hp.parameters.delta ((F.tower.history n).toHistory.time i.succ) ≤ 1 / 2)
    (s : RegularSlice F.observation) {B C₀ r ρ : ℝ} (hC₀ : 0 < C₀) (hr : 0 < r)
    (hbud : 4 * B < C₀ ^ 2)
    {a' ae a : Icc (0 : ℝ) (sliceTowerHistory s).horizon} (ha'e : a' ≤ ae) (hea : ae ≤ a)
    (hTrc : Trc ≤ (ae : ℝ))
    (hnom : ∀ m (i : Fin (F.tower.history m).eventCount),
      (F.tower.history m).time i.succ ∈ Icc (ae : ℝ) a →
      ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r)
    {y : ((sliceTowerHistory s).stageAt a).Carrier}
    (Y : BackwardPointTrace (sliceTowerHistory s) ((sliceTowerHistory s).activeStage a')
      ((sliceTowerHistory s).activeStage a)
      ((sliceTowerHistory s).activeStage_mono (ha'e.trans hea)) y)
    (hBig : ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a' ≤ w) (hwa : w ≤ a),
      ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage w) w)
          (Y.point ((sliceTowerHistory s).activeStage w)
            ((sliceTowerHistory s).activeStage_mono haw)
            ((sliceTowerHistory s).activeStage_mono hwa)) ρ,
        metricScalarAt ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage w) w) q ≤ B / r ^ 2) :
    ∀ (i : Fin (sliceTowerHistory s).eventCount)
      (hf : (sliceTowerHistory s).activeStage ae ≤ i.castSucc)
      (hl : i.succ ≤ (sliceTowerHistory s).activeStage a)
      (U : Set ((sliceTowerHistory s).stage i.succ).Carrier),
      U ⊆ riemannianBallOf ((sliceTowerHistory s).event i).outputMetric
        (Y.point i.succ (((sliceTowerHistory s).activeStage_mono ha'e).trans
          (hf.trans i.castSucc_lt_succ.le)) hl) ρ →
      U ⊆ interior (range ((sliceTowerHistory s).event i).oldOutput) :=
  strip_barrier (sliceTowerHistory s) (Hp.records (sliceTowerIndex s)) hC₀ hr hbud
    (hscale (sliceTowerIndex s)) ha'e hea
    (fun i hi => hrc (sliceTowerIndex s) i (hTrc.trans hi.1))
    (fun i hi => hnom (sliceTowerIndex s) i hi) Y hBig

end DifferentialGeometry.RicciFlow.LongTime
