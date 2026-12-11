module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.EventTimeTranslation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Metric.PullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionCompatibleFlows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ReducedAction
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Metric.Noncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBackwardStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section HistoryRestrictionBasicSource

noncomputable section

open Set TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian MeasureTheory
open DifferentialGeometry DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.History
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.scalar_backwardPointTrace_eq_of_survivor_identity
    (K : EventData.ObservedHistory.{u}) (tn a w : Icc (0 : ℝ) K.horizon) (haw : a ≤ w) (hwt : w ≤ tn)
    {R : ℝ} (hR : 0 < R) {W : Opens (K.stageAt tn).Carrier}
    (h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel W)
    (f : (j : K.StageInterval (K.activeStage a) (K.activeStage tn)) → W →
      (K.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hcross : ∀ (i : Fin K.eventCount) (hi : K.activeStage a ≤ i.castSucc)
        (hl : i.succ ≤ K.activeStage tn), ∀ x : W,
      (K.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    (hlast : ∀ x : W, f ⟨K.activeStage tn, K.activeStage_mono (haw.trans hwt), le_rfl⟩ x = x.val)
    {σ : ℝ} (hσ : (w : ℝ) = tn + σ / R)
    (hid : ∀ j : K.StageInterval (K.activeStage a) (K.activeStage tn),
      (tn : ℝ) + σ / R ∈ K.stageDomain j.val →
        h σ = scaleMetric R hR (localPullMetric (K.stageMetric j.val ((tn : ℝ) + σ / R)) (f j)
          (hf j)))
    (x : W) (Bt : BackwardPointTrace K (K.activeStage w) (K.activeStage tn)
      (K.activeStage_mono hwt) x.val) :
    metricScalarAt (K.stageMetric (K.activeStage w) w)
        (Bt.point (K.activeStage w) le_rfl (K.activeStage_mono hwt)) =
      R * metricScalarAt (h σ) x := by
  have haw' : K.activeStage a ≤ K.activeStage w := K.activeStage_mono haw
  let B : BackwardPointTrace K (K.activeStage w) (K.activeStage tn)
      (K.activeStage_mono hwt) x.val :=
    { point := fun j hj hl => f ⟨j, haw'.trans hj, hl⟩ x
      endpoint_eq := hlast x
      crossing := fun i hi hl => hcross i (haw'.trans hi) hl x }
  let j₀ : K.StageInterval (K.activeStage a) (K.activeStage tn) :=
    ⟨K.activeStage w, haw', K.activeStage_mono hwt⟩
  have hpt : Bt.point (K.activeStage w) le_rfl (K.activeStage_mono hwt) = f j₀ x :=
    BackwardPointTrace.point_unique Bt B _ le_rfl _
  have hdom : (tn : ℝ) + σ / R ∈ K.stageDomain j₀.val := hσ ▸ K.activeStage_mem w
  rw [hpt, hid j₀ hdom, ← DifferentialGeometry.localPullMetric_scaleMetric
      (K.stageMetric j₀.val ((tn : ℝ) + σ / R)) (f j₀) (hf j₀) R hR,
    metricScalarAt_localPullMetric_scaleMetric
      (K.stageMetric j₀.val ((tn : ℝ) + σ / R)) (f j₀) (hf j₀) hR,
    ← hσ, mul_inv_cancel_left₀ hR.ne']

theorem exists_noncollapsedBefore_radius_enlargement
    {κ ρ σ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ (H : RetainedCoreHistory.{u}) (t₀ : ℝ),
      H.NoncollapsedBefore κ ρ t₀ → H.NoncollapsedBefore κ' σ t₀ := by
  let a : ℝ := min 1 (ρ / σ)
  have ha : 0 < a := lt_min one_pos (div_pos hρ hσ)
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  refine ⟨κ * a ^ 3, mul_pos hκ ha3, ?_⟩
  intro H t₀ hnc t p r ht hr hball
  let : MeasurableSpace (H.toHistory.stageAt t).Carrier :=
    borel (H.toHistory.stageAt t).Carrier
  let : BorelSpace (H.toHistory.stageAt t).Carrier := ⟨rfl⟩
  let g := H.toHistory.stageMetric (H.toHistory.activeStage t) t
  let μ : MeasureTheory.Measure (H.toHistory.stageAt t).Carrier :=
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.toHistory.stageAt t).Carrier g
  obtain ⟨κ', hκ', hκ'eq, hbound⟩ :=
    exists_noncollapsed_radius_enlargement_of_monotone_balls
      (μ := μ) 3 (fun q s => riemannianBallOf g q s)
      (fun q s => H.toHistory.isParabolicallyRmControlledBall t q s)
      (fun q r s hrs => riemannianBallOf_mono g q hrs)
      (fun q r s hs hrs hP => hP.mono_radius H.toHistory hs hrs)
      hκ hρ hσ
  have hsmall : ∀ q s, 0 < s → s ≤ ρ →
      H.toHistory.isParabolicallyRmControlledBall t q s →
      ENNReal.ofReal (κ * s ^ 3) ≤ μ (riemannianBallOf g q s) := by
    intro q s hs hsρ hcontrolled
    rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hs.le]
    exact hnc t q s ht hsρ hcontrolled
  have hlarge := hbound hsmall p r hball.1 hr hball
  have hκ'a : κ' = κ * a ^ 3 := by simpa only [a] using hκ'eq
  rw [hκ'a, ENNReal.ofReal_mul (mul_pos hκ ha3).le, ENNReal.ofReal_pow hball.1.le]
    at hlarge
  simpa only [μ, g] using hlarge

end DifferentialGeometry.RicciFlow.Surgery.History

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_compatible_common_flows_of_common_depth (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (ρ : ℕ → ℝ) {τ K : ℝ}
    (h : ∀ k, H.isTracedRegion t p (ρ k) τ K) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - τ ∧
      ∃ (U : ℕ → TopologicalSpace.Opens (H.stageAt t).Carrier)
        (S : ∀ k, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U k)),
        (∀ k, (U k : Set (H.stageAt t).Carrier) =
          riemannianBallOf (H.stageMetric (H.activeStage t) t) p (ρ k)) ∧
        (∀ k, IsSolutionOn (S k) (Analysis.TimeInterval.RealTimeInterval.closed a.val t.val hat)) ∧
        (∀ k, ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain (H.activeStage t) →
          (S k).metric v = (H.stageMetric (H.activeStage t) v).restrictOpen (U k)) ∧
        (∀ k, ∀ v ∈ Icc a.val t.val, ∀ x : U k,
          normSq0S ((S k).metric v) x 4 ((S k).rm04 v x) ≤ K ^ 2) ∧
        ∀ k l, ∀ v ∈ Icc a.val t.val,
          ((S k).metric v).restrictOpenOfSubset (inf_le_left : U k ⊓ U l ≤ U k) =
            ((S l).metric v).restrictOpenOfSubset (inf_le_right : U k ⊓ U l ≤ U l) := by
  obtain ⟨a, hat, ha, U, S, hU, hS, hcurrent, hRm, hcompat⟩ :=
    ObservedHistory.exists_compatible_common_flows H t p ρ (fun _ => τ) (fun _ => K) h
  have hval : ∀ k, (a k).val = (a 0).val := fun k => by rw [ha k, ha 0]
  have hwin : ∀ k, Icc (a 0).val t.val = Icc (a k).val t.val := fun k => by rw [hval k]
  refine ⟨a 0, hat 0, ha 0, U,
    fun k => (S k),
    hU, fun k => ?_, fun k v hv => ?_, fun k v hv => ?_, fun k l v hv => ?_⟩
  · refine isSolutionOn_timeRestrict (hS k) ?_ ?_
    · change Icc (a 0).val t.val ⊆ Icc (a k).val t.val
      rw [hwin k]
    · change Ioo (a 0).val t.val ⊆ Ioo (a k).val t.val
      rw [hval k]
  · rw [hwin k] at hv
    exact hcurrent k v hv
  · rw [hwin k] at hv
    exact hRm k v hv
  · have hmax : max (a k).val (a l).val = (a 0).val := by rw [hval k, hval l, max_self]
    exact hcompat k l v (by rw [hmax]; exact hv)

theorem exists_stage_reducedAction_minimizer (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (H.activeStage t) < t.val)
    (T τ : ℝ) (hτ : 0 < τ)
    (hleft : H.time (H.activeStage t) < T - τ) (hright : T < t.val)
    (x y : (H.stage (H.activeStage t)).Carrier)
    (α₀ : ℝ → (H.stage (H.activeStage t)).Carrier)
    (hα₀ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α₀)
    (h₀ : α₀ 0 = x) (h₁ : α₀ (Real.sqrt τ) = y) :
    ∃ α : ℝ → (H.stage (H.activeStage t)).Carrier,
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ α ∧ α 0 = x ∧ α (Real.sqrt τ) = y ∧
      LGeometry.Cost.isRegularizedAdmissible (squareRootReparametrization α) ∧
      LGeometry.Cost.reducedAction (H.stageMetric (H.activeStage t)) T τ (squareRootReparametrization α) =
        LGeometry.Cost.reducedLength (H.stageMetric (H.activeStage t)) T LGeometry.Cost.isRegularizedAdmissible x τ y := by
  have hreg : Icc (T - τ) T ⊆
      (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed
        (H.time (H.activeStage t)) t.val ht.le).regular :=
    fun s hs => ⟨hleft.trans_le hs.1,hs.2.trans_lt hright⟩
  obtain ⟨α,hα,h0,h1,hadm,hact⟩ := LGeometry.Cost.exists_reducedAction_minimizer_of_regular_interval
    (H.closedPrefixAt t ht).flow (H.closedPrefixAt t ht).equation T τ hτ hreg x y α₀ hα₀ h₀ h₁
  have hmetric : (H.closedPrefixAt t ht).flow.metric = H.stageMetric (H.activeStage t) :=
    funext (H.closedPrefixAt_metric t ht)
  exact ⟨α,hα,h0,h1,hadm,hmetric ▸ hact⟩

theorem exists_stage_reducedAction_minimizer_at_scale (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (H.activeStage t) < t.val)
    (T r : ℝ) (hr : 0 < r)
    (hleft : H.time (H.activeStage t) < T - r ^ 2) (hright : T < t.val)
    (x y : (H.stage (H.activeStage t)).Carrier)
    (α₀ : ℝ → (H.stage (H.activeStage t)).Carrier)
    (hα₀ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α₀)
    (h₀ : α₀ 0 = x) (h₁ : α₀ r = y) :
    ∃ α : ℝ → (H.stage (H.activeStage t)).Carrier,
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ α ∧ α 0 = x ∧ α r = y ∧
      LGeometry.Cost.isRegularizedAdmissible (squareRootReparametrization α) ∧
      LGeometry.Cost.reducedAction (H.stageMetric (H.activeStage t)) T (r ^ 2) (squareRootReparametrization α) =
        LGeometry.Cost.reducedLength (H.stageMetric (H.activeStage t)) T LGeometry.Cost.isRegularizedAdmissible x (r ^ 2) y := by
  simpa only [Real.sqrt_sq hr.le] using H.exists_stage_reducedAction_minimizer
    t ht T (r ^ 2) (sq_pos_of_pos hr) hleft hright x y α₀ hα₀ h₀
    (by simpa only [Real.sqrt_sq hr.le] using h₁)

theorem stageMetric_castSucc (H : ObservedHistory.{u}) (i : Fin H.eventCount) :
    H.stageMetric i.castSucc = (H.event i).incoming.flow.metric := by
  unfold ObservedHistory.stageMetric
  rw [Fin.lastCases_castSucc]

theorem isTracedRegion.recenter {H : ObservedHistory.{u}}
    {t : Icc (0 : ℝ) H.horizon} {p q : (H.stageAt t).Carrier} {ρ τ K r : ℝ}
    (h : H.isTracedRegion t p ρ τ K) (hr : 0 < r)
    (hbuffer : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q +
      ENNReal.ofReal r ≤ ENNReal.ofReal ρ) :
    H.isTracedRegion t q r τ K := by
  obtain ⟨_, hτ, a, hat, ha, htrace⟩ := h
  let em : EMetricSpace (H.stageAt t).Carrier :=
    inducedEMetricSpace (H.stageMetric (H.activeStage t) t)
  have hem : ∀ a b : (H.stageAt t).Carrier,
      em.edist a b = riemannianEDistOf (H.stageMetric (H.activeStage t) t) a b :=
    fun _ _ => rfl
  have hdist : em.edist q p ≠ ⊤ := by
    rw [hem q p, riemannianEDistOf_comm]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((le_add_right le_rfl).trans hbuffer)
  have hle : em.edist q p + ENNReal.ofReal r ≤ ENNReal.ofReal ρ := by
    rw [hem q p, riemannianEDistOf_comm]
    exact hbuffer
  have hsub : @Metric.eball (H.stageAt t).Carrier em.toEDist q (ENNReal.ofReal r) ⊆
      @Metric.eball (H.stageAt t).Carrier em.toEDist p (ENNReal.ofReal ρ) :=
    @Metric.eball_subset (H.stageAt t).Carrier (H.stageAt t).topology
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (H.stageAt t).Carrier em.toPseudoEMetricSpace)
      q p (ENNReal.ofReal r) (ENNReal.ofReal ρ) hle hdist
  refine ⟨hr, hτ, a, hat, ha, fun x hx => htrace x ?_⟩
  have hx' : x ∈ @Metric.eball (H.stageAt t).Carrier em.toEDist q (ENNReal.ofReal r) := by
    change em.edist x q < ENNReal.ofReal r
    rw [hem x q, riemannianEDistOf_comm]
    exact hx
  have hres := hsub hx'
  change em.edist x p < ENNReal.ofReal ρ at hres
  rw [hem x p, riemannianEDistOf_comm] at hres
  exact hres

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem scalar_le_two_mul_along_backward_traces_of_depth_step (H : RetainedCoreHistory.{u})
    {Ctime : ℝ≥0} {qcan M : ℝ} {u' u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 0 < M) (hqcan : qcan ≤ M) (htime : Ctime * M * ((u : ℝ) - u') ≤ 1 / 2)
    (U : Set (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hU : ∀ x ∈ U, ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u ≤ w) (hwt : w ≤ t)
        (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
          (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
        (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
        metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
          (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
            (H.toHistory.activeStage_mono hvt)) ≤ M) :
    ∀ x ∈ U, ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u' ≤ w) (hwt : w ≤ t)
      (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
        (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
      (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
        (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
          (H.toHistory.activeStage_mono hvt)) ≤ 2 * M := by
  intro x hx w hu'w hwt B v hwv hvt
  by_cases huw : u ≤ w
  · exact (hU x hx w huw hwt B v hwv hvt).trans (by linarith)
  have hwu : w ≤ u := (lt_of_not_ge huw).le
  have hdepth : Ctime * M * ((u : ℝ) - w) ≤ 1 / 2 := by
    have hw : (u' : ℝ) ≤ w := hu'w
    have hC : 0 ≤ (Ctime : ℝ) * M := mul_nonneg Ctime.coe_nonneg hM.le
    nlinarith
  exact H.scalar_le_two_mul_of_backwardPointTrace_of_scalar_le_above hwu hut B hslabs hcurrent
    hfinal hM hqcan (fun v' hwv' hv't huv' => hU x hx u le_rfl hut
      (B.restrictFirst (H.toHistory.activeStage_mono hwu) (H.toHistory.activeStage_mono hut))
      v' huv' hv't) hdepth v hwv hvt

theorem scalar_le_along_backward_traces_at_scale_of_depth_step (H : RetainedCoreHistory.{u})
    {Ctime : ℝ≥0} {qcan R Q T T' : ℝ} {u' u t : Icc (0 : ℝ) H.toHistory.horizon}
    (hR : 0 < R) (hQ : 0 < Q) (hstep : 4 * Ctime * Q * (T' - T) ≤ 1)
    (hu : (u : ℝ) = t - T / R) (hu' : (u' : ℝ) = t - T' / R) (hut : u ≤ t)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hqcan : qcan ≤ 2 * (Q * R))
    (U : Set (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hU : ∀ x ∈ U, ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u ≤ w) (hwt : w ≤ t)
        (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
          (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
        (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
        metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
          (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
            (H.toHistory.activeStage_mono hvt)) ≤ 2 * (Q * R)) :
    ∀ x ∈ U, ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u' ≤ w) (hwt : w ≤ t)
      (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
        (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
      (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
        (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
          (H.toHistory.activeStage_mono hvt)) ≤ 2 * ((2 * Q) * R) := by
  have hgap : (u : ℝ) - u' = (T' - T) / R := by
    rw [hu, hu']
    ring
  have htime : Ctime * (2 * (Q * R)) * ((u : ℝ) - u') ≤ 1 / 2 := by
    rw [hgap]
    have heq : (Ctime : ℝ) * (2 * (Q * R)) * ((T' - T) / R) = (4 * Ctime * Q * (T' - T)) / 2 := by
      field_simp
      ring
    rw [heq]
    linarith
  have h := H.scalar_le_two_mul_along_backward_traces_of_depth_step hut hslabs hcurrent
    hfinal (by positivity) hqcan htime U hU
  intro x hx w hu'w hwt B v hwv hvt
  have hb := h x hx w hu'w hwt B v hwv hvt
  linarith

theorem extendAt_stageAt_iff (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    (Q : ∀ K : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u},
      SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel K.Carrier → K.Carrier → Prop)
    (y : (H.stage (Fin.last H.eventCount)).Carrier)
    (yh : ((H.extendAt hend G hG hat hts).toHistory.stageAt
      (H.extendAtTime hend G hG hat hts)).Carrier) (hy : HEq yh y) :
    Q ((H.extendAt hend G hG hat hts).toHistory.stageAt (H.extendAtTime hend G hG hat hts))
        ((H.extendAt hend G hG hat hts).toHistory.stageMetric
          ((H.extendAt hend G hG hat hts).toHistory.activeStage
            (H.extendAtTime hend G hG hat hts)) (H.extendAtTime hend G hG hat hts)) yh ↔
      Q (H.stage (Fin.last H.eventCount)) (G.flow.metric t) y := by
  have hlast : (H.extendAt hend G hG hat hts).toHistory.activeStage
      (H.extendAtTime hend G hG hat hts) = Fin.last H.eventCount :=
    H.activeStage_extendHorizon_eq_last (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      (H.extendAtTime hend G hG hat hts) hat.le
  have hmet : (H.extendAt hend G hG hat hts).toHistory.stageMetric (Fin.last H.eventCount)
      (H.extendAtTime hend G hG hat hts) = G.flow.metric t :=
    H.stageMetric_extendHorizon_last_of_mem_Icc (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      ⟨hat.le, le_rfl⟩
  revert yh
  change ∀ yh : ((H.extendAt hend G hG hat hts).toHistory.stage
      ((H.extendAt hend G hG hat hts).toHistory.activeStage
        (H.extendAtTime hend G hG hat hts))).Carrier, HEq yh y →
    (Q ((H.extendAt hend G hG hat hts).toHistory.stage
        ((H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts)))
      ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts)) (H.extendAtTime hend G hG hat hts)) yh ↔ _)
  generalize (H.extendAt hend G hG hat hts).toHistory.activeStage
    (H.extendAtTime hend G hG hat hts) = k at hlast ⊢
  subst hlast
  intro yh hy
  obtain rfl := eq_of_heq hy
  rw [hmet]
  exact Iff.rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
end

end HistoryRestrictionBasicSource

set_option autoImplicit false
noncomputable section
open Set
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

def SurgeryEventControl {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) : Prop :=
  E.incoming.SingularEndpoint ∧ E.transition.boundaryFrameReversing ∧
    E.toMetricCutCapEvent.poincareStandardDiscarded

def HistoryEventControl (H : RetainedCoreHistory.{u}) : Prop :=
  ∀ i, SurgeryEventControl (H.coreEvent i)

theorem event_control_transport
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : RetainedCoreEvent P Q a s) (h : SurgeryEventControl E) :
    SurgeryEventControl (RetainedCoreEvent.transport hP hQ ha hs E) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  exact h

theorem event_control_translate {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (h : SurgeryEventControl E) (c : ℝ) :
    SurgeryEventControl (translateRetainedCoreEvent E c) :=
  ⟨(translated_event_singular E c).mpr h.1,h.2⟩

theorem controlled_event_geometry {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : RetainedCoreEvent P Q a s) (h : SurgeryEventControl E) :
    DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry E.toMetricCutCapEvent :=
  DifferentialGeometry.RicciFlow.Surgery.metric_event_geometry E.toMetricCutCapEvent h.2.1 h.2.2

theorem history_control_append {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (H : RetainedCoreHistory.{u}) (hH : HistoryEventControl H) {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hi : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (hE : SurgeryEventControl E) :
    HistoryEventControl (H.appendEvent E.incoming.lt E hi) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    change SurgeryEventControl (H.extendCoreEventFamily E (Fin.last H.eventCount))
    rw [H.extendCoreEventFamily_last]
    exact event_control_transport _ _ _ _ E hE
  | cast i =>
    change SurgeryEventControl (H.extendCoreEventFamily E i.castSucc)
    rw [H.extendCoreEventFamily_castSucc]
    exact event_control_transport _ _ _ _ (H.coreEvent i) (hH i)

theorem history_control_extend
    (H : RetainedCoreHistory.{u}) (hH : HistoryEventControl H) {T : ℝ}
    (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab
      (H.time (Fin.last H.eventCount)) T)
    (hi : S.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    HistoryEventControl (H.extendHorizon T hT S hi) := hH

end DifferentialGeometry.RicciFlow.Surgery
