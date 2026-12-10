module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventPrefixTraceInvariance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthScalarControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstExitCeiling
public import DifferentialGeometry.Analysis.Asymptotics.Thresholds
public import DifferentialGeometry.Analysis.Calculus.Inequalities.Elementary

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hceil_of_firstExit_extendAt_sepT {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg Cball Qb r : ℝ}
    {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    (hC2 : 0 ≤ C2') (hr : 0 < r)
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (Kh : ℕ → EventData.ObservedHistory.{u})
    (hKh : Kh = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (a₀ : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a₀ n)
    (hpin : ∀ n (t : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage t) t) (a₀ n + t) x)
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (q : ℕ → Surgery.Topology.CutoffParameters) (T₀ : ℕ → ℝ) (hT₀ : ∀ n, T₀ n ≤ aSeed n)
    (records : ∀ n (e : Fin (Kh n).eventCount), T₀ n ≤ (Kh n).time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Kh n) e (q n))
    (hOld : ∀ n (e : Fin (Kh n).eventCount), T₀ n ≤ (Kh n).time e.succ →
      ((Kh n).event e).old = ((Kh n).event e).transition.trace.retainedCore)
    (hcan : ∀ n (e : Fin (Kh n).eventCount) (he : T₀ n ≤ (Kh n).time e.succ) b,
      ((records n e he).static b).hasCanonicalWindow)
    (hDm : ∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius)
    (hacc : ∀ n : ℕ, (q n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hm : ∀ n, 2 ≤ (q n).modelOrder)
    (hsepT : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop, ∀ (e : Fin (Kh n).eventCount)
      (he : T₀ n ≤ (Kh n).time e.succ) b, (σ n : ℝ) - T / R n < (Kh n).time e.succ →
        2 * max (3 / r ^ 2) (C * R n) < ((records n e he).static b).neck.scale)
    (hfin : ∀ n, riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) (y n) ≠ ⊤) :
    ∀ D T : ℝ, 0 < D → 0 < T → 2 * Ctime' * Qb * T ≤ 1 → ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) x ≤ Cball * R n) →
      ∀ uu : Icc (0 : ℝ) (Kh n).horizon, (uu : ℝ) = σ n - T / R n →
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (w : Icc (0 : ℝ) (Kh n).horizon) (_ : uu ≤ w) (hwσ : w ≤ σ n)
        (B : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage w) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hwσ) x)
        (v : Icc (0 : ℝ) (Kh n).horizon) (hwv : w ≤ v) (hvσ : v ≤ σ n),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (B.point ((Kh n).activeStage v) ((Kh n).activeStage_mono hwv)
            ((Kh n).activeStage_mono hvσ)) ≤ 2 * (Qb * R n) := by
  subst hKh
  obtain ⟨ε₀, hε₀, hCX⟩ := EventData.ObservedHistory.exists_extendAt_ceiling.{u}
  have hQ1 : 1 ≤ Qb := (le_max_right _ _).trans hQb
  obtain ⟨c, hc, hnum⟩ := crossSlab_numerics (C2' := C2') hC2 hQ1 hr
  intro D T hD hT hstep
  have hacc0 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ ε₀ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε₀)
  filter_upwards [hacc0, hwin T hT, hRlim.eventually_ge_atTop 1,
    hL.eventually_gt_atTop (2 * (D + 8 * T / c)),
    hL.eventually_ge_atTop (4 * (localPropagationRadius C2' / Real.sqrt (2 * Qb))),
    hL.eventually_ge_atTop (T + 1),
    hsepT T hT (2 * Qb) (by linarith only [hQ1])] with n hεn hwn hRn hL1 hL2 hL3 hsc
  intro hball uu huu x hx w huw hwσ B v hwv hvσ
  have huw' : (uu : ℝ) ≤ w := huw
  have hTw : (σ n : ℝ) - T / R n ≤ w := huu ▸ huw'
  obtain ⟨ℓ, K, hℓ, hKℓ, hℓr, hKr, hKC, hℓρ, hρL, hmarg⟩ :=
    hnum (R := R n) (L := L n) (D := D) (T := T) hRn
      (by linarith only [hL1]) (by linarith only [hL2])
  have haS : (aSeed n : ℝ) ≤ w := hwn.trans hTw
  have hTL : T ≤ L n ^ 2 := by nlinarith only [hL3, hT, sq_nonneg (L n - 1)]
  have haL : (σ n : ℝ) - L n ^ 2 / R n ≤ w := by
    have h := (div_le_div_iff_of_pos_right (hR n)).2 hTL
    linarith only [h, hTw]
  have hdepth : (σ n : ℝ) - w ≤ T / R n := by linarith only [hTw]
  have hRa' : 1 ≤ R n * w := (hRa n).trans (mul_le_mul_of_nonneg_left haS (hR n).le)
  exact hCX hC2 (H n) (hend n) (G n) (hGi n) (hat n) (hts n) (haT n) (hsmall n) (hclock n)
    (seedTrace n) (ha₀ n) (hpin n) (hsT n) (has n) (y n) (L n) (hR n) (hgood n) hQb hstep haS hwσ
    haL hdepth hRa'
    (hball x hx) B hℓ hKℓ hℓr hKr hKC hℓρ hρL ((hT₀ n).trans haS) (records n) (hOld n)
    (hcan n) (hDm n) ((hacc n).trans hεn) (hm n)
    (fun e he b hlt => (mul_assoc (2 : ℝ) Qb (R n)) ▸
      hsc e he b (lt_of_le_of_lt hTw hlt))
    hx (hfin n) hmarg v hwv hvσ

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hceilQ_of_firstExit_sepT {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg r : ℝ}
    {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    (hC2 : 0 ≤ C2') (hr : 0 < r)
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (Kh : ℕ → EventData.ObservedHistory.{u})
    (hKh : Kh = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (a₀ : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a₀ n)
    (hpin : ∀ n (t : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage t) t) (a₀ n + t) x)
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (q : ℕ → Surgery.Topology.CutoffParameters) (T₀ : ℕ → ℝ) (hT₀ : ∀ n, T₀ n ≤ aSeed n)
    (records : ∀ n (e : Fin (Kh n).eventCount), T₀ n ≤ (Kh n).time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Kh n) e (q n))
    (hOld : ∀ n (e : Fin (Kh n).eventCount), T₀ n ≤ (Kh n).time e.succ →
      ((Kh n).event e).old = ((Kh n).event e).transition.trace.retainedCore)
    (hcan : ∀ n (e : Fin (Kh n).eventCount) (he : T₀ n ≤ (Kh n).time e.succ) b,
      ((records n e he).static b).hasCanonicalWindow)
    (hDm : ∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius)
    (hacc : ∀ n : ℕ, (q n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hm : ∀ n, 2 ≤ (q n).modelOrder)
    (hsepT : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop, ∀ (e : Fin (Kh n).eventCount)
      (he : T₀ n ≤ (Kh n).time e.succ) b, (σ n : ℝ) - T / R n < (Kh n).time e.succ →
        2 * max (3 / r ^ 2) (C * R n) < ((records n e he).static b).neck.scale)
    (hfin : ∀ n, riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) (y n) ≠ ⊤) :
    ∀ Q : ℝ, 2 ≤ Q → ∀ A T : ℝ, 0 < A → 0 < T →
      2 * Ctime' * max (max Q Cg) 1 * T ≤ 1 → ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (A / Real.sqrt (R n)),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) x ≤ Q * R n) →
      ∀ uu : Icc (0 : ℝ) (Kh n).horizon, (uu : ℝ) = σ n - T / R n →
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (A / Real.sqrt (R n)),
      ∀ (w : Icc (0 : ℝ) (Kh n).horizon) (_ : uu ≤ w) (hwσ : w ≤ σ n)
        (B : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage w) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hwσ) x)
        (v : Icc (0 : ℝ) (Kh n).horizon) (hwv : w ≤ v) (hvσ : v ≤ σ n),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (B.point ((Kh n).activeStage v) ((Kh n).activeStage_mono hwv)
            ((Kh n).activeStage_mono hvσ)) ≤ 2 * (max (max Q Cg) 1 * R n) := by
  intro Q hQ
  exact EventData.ObservedHistory.hceil_of_firstExit_extendAt_sepT (Cball := Q) hC2 hr hend hGi hat hts Kh hKh Tn aSeed σ
    haT hsT has pT hsmall hclock seedTrace a₀ ha₀ hpin y R L hR hRlim hL hgood le_rfl hwin hRa q T₀
    hT₀ records hOld hcan hDm hacc hm hsepT hfin

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hsepT_of_hsepX {r : ℝ} (hr : 0 < r)
    (Hs : ℕ → EventData.ObservedHistory.{u}) (ts aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (R : ℕ → ℝ)
    (hRlim : Tendsto R atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ ts n - T / R n)
    (qX : ℕ → Surgery.Topology.CutoffParameters) (T₀X : ℕ → ℝ)
    (recordsX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Hs n) e (qX n))
    (hsepX : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ (e : Fin (Hs n).eventCount)
      (he : T₀X n ≤ (Hs n).time e.succ) b, (aSeed n : ℝ) < (Hs n).time e.succ →
        M * R n < ((recordsX n e he).static b).neck.scale) :
    ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop, ∀ (e : Fin (Hs n).eventCount)
      (he : T₀X n ≤ (Hs n).time e.succ) b, (ts n : ℝ) - T / R n < (Hs n).time e.succ →
        2 * max (3 / r ^ 2) (C * R n) < ((recordsX n e he).static b).neck.scale := by
  intro T hT C hC
  filter_upwards [hsepX (2 * (3 / r ^ 2) + 2 * C), hwin T hT, hRlim.eventually_ge_atTop 1]
    with n h1 h2 h3
  intro e he b hlt
  have ha : (0 : ℝ) ≤ 3 / r ^ 2 := by positivity
  exact (DifferentialGeometry.Analysis.two_max_le ha hC h3).trans_lt (h1 e he b (lt_of_le_of_lt h2 hlt))

end ObservedHistory

open EventData.ObservedHistory in
theorem depthExtendable_of_lateHamiltonIvey
    {Ctime : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {D θcap qcan s t T₀ : ℕ → ℝ} {p pF : ℕ → Surgery.Topology.CutoffParameters} {δb : ℕ → ℝ}
    {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {records : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n)}
    (recordsF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (pF n))
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    {a₀ : ℕ → ℝ} (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((H n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((H n).initialMetric 0) x)
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      (pF n).delta ((H n).time i.succ) ≤ δb n)
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n * ((records n i hi).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    (hpinch : ∀ n, (∀ j : Fin (H n).eventCount, Perelman.PhiAlmostNonnegative
        ((H n).toHistory.event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (T₀ n)) phi) ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩ Ici (T₀ n)) phi)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (hnot : ∀ n, ¬ ∃ (j : Fin (H n).eventCount) (hj : T₀ n ≤ (H n).time j.succ)
      (hl : j.succ ≤ Fin.last (H n).eventCount)
      (A : Surgery.Topology.BackwardPointTrace (H n).toHistory j.succ (Fin.last (H n).eventCount) hl (y n))
      (b : ((H n).toHistory.event j).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point j.succ le_rfl hl = ((records n j hj).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - (H n).time j.succ ≤ θcap n * (((records n j hj).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (y n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop)
    (Hs : ℕ → EventData.ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
    (hys : ∀ n, HEq (ys n) (y n)) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n))
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    {eps C1' C2' Cg : ℝ} {Ctime' : ℝ≥0}
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, ts n ≤ Tn n) (has : ∀ n, aSeed n ≤ ts n)
    (pT : ∀ n, ((Hs n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (Tn n)) ((Hs n).activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ ts n),
      (ts n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Hs n).stageAt v).Carrier,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
            ((seedTrace n).point ((Hs n).activeStage v) ((Hs n).activeStage_mono hav)
              ((Hs n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
                ((Hs n).activeStage_mono (hsT n))) (ys n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v) z →
        (Hs n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ ts n - T / R n)
    {r : ℝ} (hC2 : 0 ≤ C2') (hr : 0 < r)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (a₀X : ℕ → ℝ) (ha₀X : ∀ n, 0 ≤ a₀X n)
    (hpinX : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀X n + τ) x)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (qX : ℕ → Surgery.Topology.CutoffParameters) (T₀X : ℕ → ℝ) (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (recordsX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Hs n) e (qX n))
    (hOldX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      ((Hs n).event e).old = ((Hs n).event e).transition.trace.retainedCore)
    (hcanX : ∀ n (e : Fin (Hs n).eventCount) (he : T₀X n ≤ (Hs n).time e.succ) b,
      ((recordsX n e he).static b).hasCanonicalWindow)
    (hDmX : ∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (qX n).modelRadius)
    (haccX : ∀ n : ℕ, (qX n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hmX : ∀ n, 2 ≤ (qX n).modelOrder)
    (hsepT : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop, ∀ (e : Fin (Hs n).eventCount)
      (he : T₀X n ≤ (Hs n).time e.succ) b, (ts n : ℝ) - T / R n < (Hs n).time e.succ →
        2 * max (3 / r ^ 2) (C * R n) < ((recordsX n e he).static b).neck.scale)
    (hfinX : ∀ n, riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
        ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
          ((Hs n).activeStage_mono (hsT n))) (ys n) ≠ ⊤) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
    (∀ T : ℝ, 0 < T → T < Tstar → DepthExtendable Hs ts ys R σ T) →
    (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
    ∀ x ∈ riemannianBallOf ((Hs (σ i)).stageMetric
        ((Hs (σ i)).activeStage (ts (σ i))) (ts (σ i))) (ys (σ i))
        (A / Real.sqrt (R (σ i))),
    ∀ (w : Icc (0 : ℝ) (Hs (σ i)).horizon),
      (w : ℝ) = ts (σ i) - T' / R (σ i) →
    ∀ (hwt : w ≤ ts (σ i))
      (Bt : Surgery.Topology.BackwardPointTrace (Hs (σ i)) ((Hs (σ i)).activeStage w)
        ((Hs (σ i)).activeStage (ts (σ i)))
        ((Hs (σ i)).activeStage_mono hwt) x),
      metricScalarAt ((Hs (σ i)).stageMetric ((Hs (σ i)).activeStage w) w)
        (Bt.point ((Hs (σ i)).activeStage w) le_rfl
          ((Hs (σ i)).activeStage_mono hwt)) ≤
        M * R (σ i)) →
    DepthExtendable Hs ts ys R σ
      (Tstar + 1 / (32 * (((Ctime' * (max Cg 1).toNNReal : ℝ≥0) : ℝ) + 1) * (M + 1)))  := by
  subst hHs
  obtain rfl := eq_of_heq hts'
  let scalarR : ℕ → ℝ := R
  have hRfun := funext hRn
  subst hRfun
  intro φ hφ Tstar M hT hM hext hanc A hA
  have hCe : (((Ctime' * (max Cg 1).toNNReal : ℝ≥0) : ℝ)) = (Ctime' : ℝ) * max Cg 1 := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ ((zero_le_one).trans (le_max_right _ _))]
  rw [hCe]
  have hC0 : (0 : ℝ) ≤ Ctime' := Ctime'.coe_nonneg
  have hm1 : (1 : ℝ) ≤ max Cg 1 := le_max_right _ _
  set Ce : ℝ := (Ctime' : ℝ) * max Cg 1 with hCedef
  have hCe0 : 0 ≤ Ce := mul_nonneg hC0 ((zero_le_one).trans hm1)
  set Tg : ℝ := Tstar + 1 / (32 * (Ce + 1) * (M + 1)) with hTg
  set Δ : ℝ := 1 / (8 * (Ce + 1) * (M + 1)) with hΔ
  have hCe1 : 0 < Ce + 1 := add_pos_of_nonneg_of_pos hCe0 zero_lt_one
  have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos hM zero_lt_one
  have hΔ0 : 0 < Δ := one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hCe1) hM1)
  set T' : ℝ := max (Tstar - Δ / 2) (Tstar / 2) with hT'
  have hT'0 : 0 < T' := lt_max_of_lt_right (half_pos hT)
  have hT'lt : T' < Tstar :=
    max_lt (sub_lt_self _ (half_pos hΔ0)) (half_lt_self hT)
  have hTgΔ : Tg = Tstar + Δ / 4 := by
    rw [hTg, hΔ, div_div,
      show 8 * (Ce + 1) * (M + 1) * 4 = 32 * (Ce + 1) * (M + 1) by ring]
  have hgap : Tg - T' ≤ 3 * Δ / 4 := by
    have := le_max_left (Tstar - Δ / 2) (Tstar / 2)
    linarith only [this, hTgΔ]
  have hgap0 : 0 ≤ Tg - T' := by
    have : T' < Tstar := hT'lt
    linarith only [this, hTgΔ, hΔ0]
  have hTg0 : 0 < Tg := by
    rw [hTgΔ]
    exact add_pos hT (div_pos hΔ0 (by norm_num))
  set Qa : ℝ := max (max M Cg) 1 with hQadef
  have hQa1 : 1 ≤ Qa := le_max_right _ _
  have hQaCe : (Ctime' : ℝ) * Qa ≤ (Ce + 1) * (M + 1) := by
    have h1 : Qa ≤ max Cg 1 * (M + 1) := by
      refine max_le (max_le ?_ ?_) ?_ <;>
        nlinarith only [hm1, hM, le_max_left Cg 1]
    have h2 : (Ctime' : ℝ) * Qa ≤ Ce * (M + 1) := by
      rw [hCedef, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hC0
    nlinarith only [h2, hM, hCe0]
  have hstep : 2 * (Ctime' : ℝ) * Qa * (Tg - T') ≤ 1 := by
    have hpos : 0 < (Ce + 1) * (M + 1) := mul_pos hCe1 hM1
    have e1 : 2 * (Ctime' : ℝ) * Qa * (Tg - T') ≤ 2 * ((Ce + 1) * (M + 1)) * (3 * Δ / 4) := by
      have := mul_le_mul hQaCe hgap hgap0 hpos.le
      nlinarith only [this]
    have e2 : 2 * ((Ce + 1) * (M + 1)) * (3 * Δ / 4) = 3 / 16 := by
      rw [hΔ]
      field_simp [ne_of_gt hCe1, ne_of_gt hM1]
      ring
    linarith only [e1, e2]
  obtain ⟨K₁, hK₁, hev1⟩ := hext T' hT'0 hT'lt A hA
  have hev2 := hanc T' hT'0 hT'lt A hA
  set Qb : ℝ := max Qa (9 * K₁) with hQbdef
  have hQaQb : Qa ≤ Qb := le_max_left _ _
  have hQb1 : 1 ≤ Qb := hQa1.trans hQaQb
  have hK₁9 : 9 * K₁ ≤ 2 * Qb := by
    have := le_max_right Qa (9 * K₁)
    linarith only [this, hQb1]
  have hCgQb : max Cg 1 ≤ Qb :=
    (max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)).trans hQaQb
  obtain ⟨K₀, hK₀, hev3⟩ := Surgery.Topology.RetainedCoreHistory.isTracedRegion_of_scalar_bound_and_no_capWindowPoint hphi recordsF hHI
    hend hGi hcan hδF hqcan hpar hscale hbirthA hθcap hpinch hslab hat hts hderG
    (DifferentialGeometry.Analysis.eventually_one_le_of_tendsto hRlim (fun _ => rfl)) hnot hT₀
    (A := A) (T := Tg) (Q := Qb) hA hTg0 hQb1
  obtain ⟨ε₀, hε₀, hnc0⟩ := LongTime.Dist.exists_not_ageZeroCapPoint_of_scalar_lt.{u}
  obtain ⟨c, hc, hnum⟩ := crossSlab_numerics (C2' := C2') hC2 hQb1 hr
  have hεm : 0 < min ε₀ (1 / 2) := lt_min hε₀ (by norm_num)
  have hacc0 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ min ε₀ (1 / 2) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hεm)
  have hevn := (hacc0.and (hwin Tg hTg0)).and
    (((hRlim.eventually_ge_atTop 1).and
      (hL.eventually_gt_atTop (2 * (A + 8 * Tg / c)))).and
      (((hL.eventually_ge_atTop (4 * (localPropagationRadius C2' / Real.sqrt (2 * Qb)))).and
        (hL.eventually_ge_atTop (Tg + 1))).and
        ((hsepT Tg hTg0 (2 * Qb) (by linarith only [hQb1])).and
          (hRt.eventually_gt_atTop Tg))))
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [hev1, hev2, hφ.tendsto_atTop.eventually hev3,
    hφ.tendsto_atTop.eventually hevn] with i h1 h2 h3 h4
  generalize φ i = n at h1 h2 h3 h4 ⊢
  obtain ⟨⟨hεn, hwn⟩, ⟨hRn1, hL1⟩, ⟨hL2, hL3⟩, hsc, hRtn⟩ := h4
  set KH := (H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n) with hKH
  set Rn : ℝ := scalarR n with hRndef
  have hR' : 0 < Rn := lt_of_lt_of_le zero_lt_one hRn1
  have hut0 : 0 ≤ t n - Tg / Rn := by
    rw [sub_nonneg, div_le_iff₀ hR', mul_comm]
    exact hRtn.le
  let uu : Icc (0 : ℝ) KH.toHistory.horizon :=
    ⟨t n - Tg / Rn, hut0, show t n - Tg / Rn ≤ t n from sub_le_self _ (div_pos hTg0 hR').le⟩
  refine h3 (ys n) (hys n) uu rfl ?_
  intro x hx w huw hwt B v hwv hvt
  obtain ⟨-, -, a₁, ha₁t, ha₁, htr⟩ := h1
  obtain ⟨A₁, hA₁⟩ := htr x hx
  have huw' : t n - Tg / Rn ≤ (w : ℝ) := huw
  by_cases hwa : a₁ ≤ w
  · exact scalar_le_of_isRmBounded KH.toHistory hwt ha₁t hR' hK₁9 hK₁ B A₁ hA₁ v hwv
      (hwa.trans hwv) hvt
  have hwa' : w ≤ a₁ := (lt_of_not_ge hwa).le
  obtain ⟨ℓ, K, hℓ, hKℓ, hℓr, hKr, hKC, hℓρ, hρL, hmarg⟩ :=
    hnum (R := Rn) (L := L n) (D := A) (T := Tg) hRn1 (by linarith only [hL1])
      (by linarith only [hL2])
  have hL1' : 1 ≤ L n := (le_add_of_nonneg_left hTg0.le).trans hL3
  have hL0 : 0 ≤ L n := zero_le_one.trans hL1'
  have hTL : Tg ≤ L n ^ 2 :=
    calc Tg ≤ Tg + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ L n := hL3
      _ ≤ L n ^ 2 := by
        simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hL1' hL0
  have haS : aSeed n ≤ w := show (aSeed n : ℝ) ≤ w from hwn.trans huw'
  have haL : (t n : ℝ) - L n ^ 2 / Rn ≤ w := by
    have h := (div_le_div_iff_of_pos_right hR').2 hTL
    exact (sub_le_sub_left h (t n)).trans huw'
  have hdepth : (t n : ℝ) - w ≤ Tg / Rn := sub_le_comm.mp huw'
  have hRa' : 1 ≤ Rn * w := (hRa n).trans (mul_le_mul_of_nonneg_left haS hR'.le)
  have ha₁' : (a₁ : ℝ) = t n - T' / Rn := ha₁
  have hdepthx : (a₁ : ℝ) - w ≤ (Tg - T') / Rn := by
    rw [ha₁', sub_div]
    linarith only [huw']
  have hancB := h2 x hx a₁ ha₁ ha₁t (B.restrictFirst (KH.toHistory.activeStage_mono hwa')
    (KH.toHistory.activeStage_mono ha₁t))
  have hscalC := hscalC_of_traced_anchor (Qb := Qb) KH.toHistory (haT n) (seedTrace n)
    (hsT n) (has n) (ys n) (L n) hR' hL0 (hgood n) hstep hQaQb hK₁9 hK₁ haS hwa' ha₁t haL
    hdepthx B A₁ hA₁ hancB
  have hnc := fun e he w' hw' => by
    have h := hnc0 (recordsX n e he) ((haccX n).trans (hεn.trans (min_le_left _ _))) (hmX n)
      (hcanX n e he) (Dcap := (qX n).modelRadius - 1) (le_of_eq (sub_add_cancel _ _)) w' hw'
    simp only [sub_add_cancel] at h
    exact h
  have hscale' : ∀ (e : Fin KH.toHistory.eventCount) (he : T₀X n ≤ KH.toHistory.time e.succ) b,
      (w : ℝ) < KH.toHistory.time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * Rn)) < ((recordsX n e he).static b).neck.scale := by
    intro e he b hlt
    exact (mul_assoc (2 : ℝ) Qb Rn) ▸ hsc e he b (lt_of_le_of_lt huw' hlt)
  have hprotC := hprotC_scalC KH (haT n) (hsmall n) (hclock n) (seedTrace n) (hsT n)
    (has n) (ys n) (L n) haS hwt B hscalC (recordsX n) (hDmX n) hnc hscale'
  have hgV := hgoodV_scalC hC2 KH (haT n) (hsmall n) (hclock n) (seedTrace n) (ha₀X n)
    (hpinX n) (hsT n) (has n) (ys n) (L n) hR' (hgood n) hCgQb haS hwt
    (riemannianEDist_lt_near_left_at_extendAt_horizon (H n) (hend n) (G n) (hGi n) (hat n) (hts n) _)
    haL hdepth hRa' B hscalC hℓ hKℓ hℓr hKr hKC hℓρ hρL ((hT₀X n).trans haS) (recordsX n)
    (hOldX n) (hcanX n) ((haccX n).trans (hεn.trans (min_le_right _ _))) (hDmX n) hprotC hx
    (hfinX n) hmarg
  exact hscalC v hwv hvt fun v' hav' hv'σ _ => hgV v' hav' hv'σ

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_isTracedRegion_and_depthExtendable_of_firstExit_ceiling
    {Ctime : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {D θcap qcan s t T₀ : ℕ → ℝ} {p pF : ℕ → Surgery.Topology.CutoffParameters} {δb : ℕ → ℝ}
    {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {records : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n)}
    (recordsF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (pF n))
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    {a₀ : ℕ → ℝ} (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((H n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((H n).initialMetric 0) x)
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      (pF n).delta ((H n).time i.succ) ≤ δb n)
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n * ((records n i hi).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    (hpinch : ∀ n, (∀ j : Fin (H n).eventCount, Perelman.PhiAlmostNonnegative
        ((H n).toHistory.event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (T₀ n)) phi) ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩ Ici (T₀ n)) phi)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (hnot : ∀ n, ¬ ∃ (j : Fin (H n).eventCount) (hj : T₀ n ≤ (H n).time j.succ)
      (hl : j.succ ≤ Fin.last (H n).eventCount)
      (A : Surgery.Topology.BackwardPointTrace (H n).toHistory j.succ (Fin.last (H n).eventCount) hl (y n))
      (b : ((H n).toHistory.event j).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point j.succ le_rfl hl = ((records n j hj).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - (H n).time j.succ ≤ θcap n * (((records n j hj).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (y n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop)
    (Hs : ℕ → EventData.ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
    (hys : ∀ n, HEq (ys n) (y n)) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n))
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    {eps C1' C2' Cg : ℝ} {Ctime' : ℝ≥0}
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, ts n ≤ Tn n) (has : ∀ n, aSeed n ≤ ts n)
    (pT : ∀ n, ((Hs n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (Tn n)) ((Hs n).activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ ts n),
      (ts n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Hs n).stageAt v).Carrier,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
            ((seedTrace n).point ((Hs n).activeStage v) ((Hs n).activeStage_mono hav)
              ((Hs n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
                ((Hs n).activeStage_mono (hsT n))) (ys n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v) z →
        (Hs n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ ts n - T / R n)
    {r : ℝ} (hC2 : 0 ≤ C2') (hr : 0 < r)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (a₀X : ℕ → ℝ) (ha₀X : ∀ n, 0 ≤ a₀X n)
    (hpinX : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀X n + τ) x)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (qX : ℕ → Surgery.Topology.CutoffParameters) (T₀X : ℕ → ℝ) (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (recordsX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Hs n) e (qX n))
    (hOldX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      ((Hs n).event e).old = ((Hs n).event e).transition.trace.retainedCore)
    (hcanX : ∀ n (e : Fin (Hs n).eventCount) (he : T₀X n ≤ (Hs n).time e.succ) b,
      ((recordsX n e he).static b).hasCanonicalWindow)
    (hDmX : ∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (qX n).modelRadius)
    (haccX : ∀ n : ℕ, (qX n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hmX : ∀ n, 2 ≤ (qX n).modelOrder)
    (hsepT : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop, ∀ (e : Fin (Hs n).eventCount)
      (he : T₀X n ≤ (Hs n).time e.succ) b, (ts n : ℝ) - T / R n < (Hs n).time e.succ →
        2 * max (3 / r ^ 2) (C * R n) < ((recordsX n e he).static b).neck.scale)
    (hfinX : ∀ n, riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
        ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
          ((Hs n).activeStage_mono (hsT n))) (ys n) ≠ ⊤)
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (j : ∀ n, Fin (K n).eventCount) (tK : ℕ → ℝ)
    (hjt : ∀ n, (K n).time (j n).castSucc < tK n) (htj : ∀ n, tK n < (K n).time (j n).succ)
    (hHsK : ∀ n, Hs n = ((K n).eventPrefix (j n) (tK n) (hjt n) (htj n)).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier)
    (hσ : ∀ n, (ts n : ℝ) = σ n) (hysK : ∀ n, HEq (ys n) (yK n)) :
    ∃ (Cst : ℝ≥0),
    (∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((K n).toHistory.stageMetric
            ((K n).toHistory.activeStage (σ n)) (σ n)) (yK n) (A / Real.sqrt (R n)),
          metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            z ≤ Q * R n) →
        (K n).toHistory.isTracedRegion (σ n) (yK n) (A / Real.sqrt (R n)) (T / R n) (Kc * R n)) ∧
    (∀ σs : ℕ → ℕ, StrictMono σs → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
      (∀ T : ℝ, 0 < T → T < Tstar → EventData.ObservedHistory.DepthExtendable (fun n => (K n).toHistory) σ yK R σs T) →
      (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((K (σs i)).toHistory.stageMetric
          ((K (σs i)).toHistory.activeStage (σ (σs i))) (σ (σs i))) (yK (σs i))
          (A / Real.sqrt (R (σs i))),
      ∀ (w : Icc (0 : ℝ) (K (σs i)).toHistory.horizon),
        (w : ℝ) = σ (σs i) - T' / R (σs i) →
      ∀ (hwt : w ≤ σ (σs i))
        (Bt : Surgery.Topology.BackwardPointTrace (K (σs i)).toHistory ((K (σs i)).toHistory.activeStage w)
          ((K (σs i)).toHistory.activeStage (σ (σs i)))
          ((K (σs i)).toHistory.activeStage_mono hwt) x),
        metricScalarAt ((K (σs i)).toHistory.stageMetric ((K (σs i)).toHistory.activeStage w) w)
          (Bt.point ((K (σs i)).toHistory.activeStage w) le_rfl
            ((K (σs i)).toHistory.activeStage_mono hwt)) ≤
          M * R (σs i)) →
      EventData.ObservedHistory.DepthExtendable (fun n => (K n).toHistory) σ yK R σs
        (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1)))) := by
  have hceilQ := EventData.ObservedHistory.hceilQ_of_firstExit_sepT (eps := eps) (C1' := C1') (C2' := C2')
    (Ctime' := Ctime') (Cg := Cg) hC2 hr hend hGi hat hts Hs hHs Tn aSeed ts haT hsT has pT
    hsmall hclock seedTrace a₀X ha₀X hpinX ys R L hR hRlim hL hgood hwin hRa qX T₀X hT₀X recordsX
    hOldX hcanX hDmX haccX hmX hsepT hfinX
  have hextE := depthExtendable_of_lateHamiltonIvey hphi recordsF hHI hend hGi hcan hδF hqcan hpar
    hscale hbirthA hθcap hpinch hslab hat hts hderG hnot hT₀ hRt Hs ts ys R hHs hts' hys hRn hR
    hRlim Tn aSeed haT hsT has pT seedTrace L hL hgood hwin hC2 hr hsmall hclock a₀X ha₀X hpinX
    hRa qX T₀X hT₀X recordsX hOldX hcanX hDmX haccX hmX hsepT hfinX
  refine ⟨Ctime' * Real.toNNReal (max Cg 1) + Ctime' * Real.toNNReal (max Cg 1),
    EventData.ObservedHistory.hsurvive_K_of_eventPrefix hHsK hσ hysK ?_,
    EventData.ObservedHistory.hextend_K_of_eventPrefix hHsK hσ hysK (EventData.ObservedHistory.hextend_lower Hs ts ys R hR hextE)⟩
  intro A T Q hA hT hQ hstep
  exact Surgery.Topology.RetainedCoreHistory.hsurvive_no (Cball := Q) hphi recordsF hHI hend hGi hcan hδF
    hqcan hpar hscale hbirthA hθcap hpinch hslab hat hts hderG hnot hT₀ hRt Hs ts ys R hHs hts' hys
    hRn hRlim (le_max_right _ _) (hceilQ Q hQ) A T hA hT (EventData.ObservedHistory.sideCond_no hQ hT hstep)

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime
