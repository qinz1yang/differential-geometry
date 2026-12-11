module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventSlabDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedEventWindowDriverResidualRates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedShift

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def capWindowAvoidanceResidual (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier)
    (qK : ℕ → Surgery.Topology.CutoffParameters) (T₀K : ℕ → ℝ)
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n)) (a₀K : ℕ → ℝ) : Prop :=
  (∀ n, 0 < a₀K n) ∧
  (∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (qK n).modelRadius) ∧
  (∀ n, T₀K n ≤ (σ n : ℝ) - (1 / 100 : ℝ) ^ 2) ∧
  ∀ (j : ∀ n, Fin (K n).eventCount) (_hjt : ∀ n, (K n).time (j n).castSucc < (σ n : ℝ))
    (_htj : ∀ n, (σ n : ℝ) < (K n).time (j n).succ)
    (yG : ∀ n, ((K n).stage (j n).castSucc).Carrier), (∀ n, HEq (yK n) (yG n)) →
    ∀ n, ¬ ∃ (i : Fin ((K n).prefixAt (j n).castSucc).eventCount)
      (hi : T₀K n ≤ ((K n).prefixAt (j n).castSucc).time i.succ)
      (hl : i.succ ≤ Fin.last ((K n).prefixAt (j n).castSucc).eventCount)
      (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (j n).castSucc).toHistory i.succ
        (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) hl (yG n))
      (b : (((K n).prefixAt (j n).castSucc).toHistory.event i).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (qK n).modelRadius),
      A.point i.succ le_rfl hl =
          (((K n).prefixLateRecords (j n).castSucc (recordsK n) i hi).static b).window x ∧
        ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
        (σ n : ℝ) - ((K n).prefixAt (j n).castSucc).time i.succ ≤
          (1 - 1 / ((n : ℝ) + 2)) *
            ((((K n).prefixLateRecords (j n).castSucc (recordsK n) i hi).static b).neck.scale)⁻¹

theorem rescaled_high_scalar_cap_window_residual_of_cap_window_avoidance {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R : ℕ → ℝ}
    {Ctime : ℝ≥0} {ε C1 C2 Cg : ℝ} (hC2 : 0 ≤ C2)
    {qK : ℕ → Surgery.Topology.CutoffParameters} {T₀K : ℕ → ℝ}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n)}
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (qK n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (qK n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (qK n).modelOrder)
    (hT₀K : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀K n ≤ (σ n : ℝ) - T / R n)
    {pF : ℕ → Surgery.Topology.CutoffParameters}
    (recordsFK : ∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (pF n))
    (hδFK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      (pF n).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1))
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {Q a₀K : ℕ → ℝ}
    (hHIK : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀K n) x ∧
      -3 / a₀K n ≤ metricScalarAt ((K n).initialMetric 0) x)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hbirthAK : ∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀K n * ((recordsK n i hi).static b).neck.scale)
    (hpinchK : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀K n)) phi)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (hslabT : ∀ n (i : Fin (K n).eventCount),
      ((K n).toHistory.event i).incoming.DerivativeBoundBefore Ctime (Q n)
        (min ((K n).time i.succ) (Tn n : ℝ)))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - 1 ^ 2) (h1 : ∀ n, 1 ≤ (aSeed n : ℝ))
    (hsm : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) 1)
    (hhalf : ∀ n, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ σ n)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hgoodK : ∀ n, ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v)
      (hvs : v ≤ σ n), (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((K n).toHistory.stageAt v).Carrier,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
              ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (yK n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) z
          →
        (K n).toHistory.HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z)
    (hRdef : ∀ n, R n = metricScalarAt ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (σ n)) (σ n)) (yK n))
    (hRpos : ∀ n, 0 < R n) (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    (hfinK : ∀ n, riemannianEDistOf ((K n).toHistory.stageMetric
        ((K n).toHistory.activeStage (σ n)) (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (yK n) ≠ ⊤)
    (hres : capWindowAvoidanceResidual K σ yK qK T₀K recordsK a₀K) :
    rescaledHighScalarCapWindowResidual K σ yK R qK T₀K := by
  obtain ⟨ha₀pos, hDmK, hT₀Kσ, hres'⟩ := hres
  intro j hjt htj yG hyG H s t G yy hend hGi hat hts Hs ts qX T₀X ys hys
  have hnotK := hres' j hjt htj yG hyG
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_mono hRr (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hHs' : ∀ n, Hs n = ((K n).eventPrefix (j n) (σ n) (hjt n) (htj n)).toHistory :=
    fun _ => rfl
  have hσ' : ∀ n, (ts n : ℝ) = σ n := fun _ => rfl
  have hysK : ∀ n, HEq (ys n) (yK n) := fun n => (hys n).trans (hyG n).symm
  obtain ⟨aE, haTE, pTE, seedE, haa, hseedE, hsmE, hclockE⟩ :=
    EventData.ObservedHistory.exists_seedSeq_hsmall_eventPrefix hHs' hσ' Tn aSeed haT hsT has pT
      seedTrace hclock hsm hhalf
  have hgoodE := EventData.ObservedHistory.hgood_seq_of_eventPrefix (haTK := haT) (hsTK := hsT) (hasK :=
    has) (haTE := haTE)
    (hsTE := fun _ => le_rfl) (hasE := haTE)
    hHs' hσ' hysK haa hseedE hgoodK
  have hwinE := EventData.ObservedHistory.hwinE_of_clock (TnE := ts) (aE := aE)
    (fun _ => le_rfl) (fun _ => rfl) (by norm_num : (0 : ℝ) < 1 / 100) hclockE hRlim
  have hscalE := EventData.ObservedHistory.scal_of_extendAt
    (H := fun n => (K n).prefixAt (j n).castSucc)
    (G := fun n => ((K n).toHistory.event (j n)).incoming) (s := fun n => (K n).time (j n).succ)
    (y := yG) (fun n => (K n).prefixAt_time_last _) (fun n => (K n).event_initial (j n)) hjt htj
    Hs ts ys (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n)) rfl
    HEq.rfl hys (fun _ => rfl)
  have hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n) :=
    fun n => (hRdef n).trans ((EventData.ObservedHistory.metricScalarAt_eventPrefix_eq (K n) (j n) (hjt n)
      (htj n) (ts n) (σ n) (hσ' n) (ys n) (yK n) (hysK n)).symm.trans (hscalE n))
  have hσ1 : ∀ n, 1 ≤ (σ n : ℝ) := fun n => by
    have := hhalf n; have := h1 n; have := hclock n; linarith
  have hq0 : ∀ n : ℕ, 0 ≤ max ((n : ℝ) + 1) (Q n) := fun n =>
    (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1).trans (le_max_left _ _)
  refine ⟨Ctime, phi, hphi, fun n => (n : ℝ) + 1, fun n => 1 - 1 / ((n : ℝ) + 2),
    fun n => max ((n : ℝ) + 1) (Q n), T₀K, qK, pF, fun n => 1 / ((n : ℝ) + 1),
    fun n => (K n).prefixLateRecords (j n).castSucc (recordsK n),
    fun n i => (K n).geometricCutoffRecordOfPrefix (j n).castSucc
      (recordsFK n (Fin.castLE (Nat.le_of_lt_succ (j n).castSucc.isLt) i)),
    a₀K, fun n x => hHIK n x,
    fun n => (K n).prefixLateRecords_hcan (j n).castSucc (recordsK n) (hcanK n),
    fun n i hi => hδFK n (Fin.castLE (Nat.le_of_lt_succ (j n).castSucc.isLt) i) hi,
    fun n => le_max_left _ _, fun n => ⟨hacc n, le_rfl, hrad n, hord n, le_rfl⟩,
    fun n i hi b => hscaleK n (Fin.castLE (Nat.le_of_lt_succ (j n).castSucc.isLt) i) hi b,
    hbirthAK.mono fun n h i hi b => h (Fin.castLE (Nat.le_of_lt_succ (j n).castSucc.isLt) i) hi b,
    fun n => le_rfl,
    fun n => ⟨fun i => hpinchK n (Fin.castLE (Nat.le_of_lt_succ (j n).castSucc.isLt) i),
      hpinchK n (j n)⟩,
    fun n => (K n).prefix_eventSlabsDerivative (j n).castSucc (le_max_right _ _)
      (fun i => le_trans (((K n).prefixAt (j n).castSucc).toHistory.time_le_horizon_at i.succ)
        (le_trans (hjt n).le (hsT n))) (hslabT n),
    fun n => (K n).slabJ_derivativeBound (j n) (le_max_right _ _) (hq0 n) (htj n).le (hsT n)
      (hslabT n),
    hnotK, ?_, ?_, ε, C1, C2, Cg, Ctime, ts, aE, haTE, fun _ => le_rfl, haTE, pTE, seedE, L, hL,
    hgoodE, hwinE, 1 / 100, hC2, by norm_num, hsmE, hclockE, a₀K, fun n => (ha₀pos n).le, ?_, ?_,
    ?_, fun n e _ => rfl, hDmK, ?_, trivial⟩
  · intro B
    filter_upwards [hT₀K (max B 1) (lt_of_lt_of_le one_pos (le_max_right _ _))] with n hn
    change T₀K n ≤ (σ n : ℝ) -
      B / ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n)
    rw [← hRn n]
    have : B / R n ≤ max B 1 / R n :=
      div_le_div_of_nonneg_right (le_max_left _ _) (hRpos n).le
    linarith
  · change Tendsto (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n) *
      (σ n : ℝ)) atTop atTop
    have hfun : (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n) *
        (σ n : ℝ)) = fun n => R n * (σ n : ℝ) := funext fun n => by rw [← hRn n]
    rw [hfun]
    refine tendsto_atTop_mono (fun n => ?_) hRlim
    have := hRpos n; have := hσ1 n
    nlinarith
  · intro n τ x
    exact (K n).inFixedHamiltonIveyRegion_eventPrefix (j n) (hjt n) (htj n)
      (EventData.ObservedHistory.hpin_kernel K recordsFK ha₀pos hHIK n) τ x
  · intro n
    have h1' : (1 : ℝ) ≤ aE n := (h1 n).trans (haa n)
    have hR1 : (1 : ℝ) ≤ R n := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith [hRr n]
    exact one_le_mul_of_one_le_of_one_le hR1 h1'
  · intro n
    rw [hclockE n]
    exact hT₀Kσ n
  · intro n
    exact (K n).hfinX_of_eventPrefix (j n) (hjt n) (htj n) (Hs n) (hHs' n) (ts n) (σ n) (hσ' n)
      (ys n) (yK n) (hysK n) (Tn n) (aSeed n) (haT n) (hsT n) (has n) (pT n) (seedTrace n)
      (aE n) (haTE n) le_rfl (haTE n) (pTE n) (seedE n) (hseedE n) (hfinK n)

end DifferentialGeometry.RicciFlow.LongTime
