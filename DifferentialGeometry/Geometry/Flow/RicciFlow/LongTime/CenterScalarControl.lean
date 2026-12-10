module

public import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
public import DifferentialGeometry.Topology.Filter.AtTop
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TailShift

@[expose] public section
section x_descaf_design_110_20


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (DepthExtendable)

theorem residual_of_event_prefix {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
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
    (hRpos : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop) (hR1all : ∀ n, 1 ≤ R n)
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
  have hHs' : ∀ n, Hs n = ((K n).eventPrefix (j n) (σ n) (hjt n) (htj n)).toHistory :=
    fun _ => rfl
  have hσ' : ∀ n, (ts n : ℝ) = σ n := fun _ => rfl
  have hysK : ∀ n, HEq (ys n) (yK n) := fun n => (hys n).trans (hyG n).symm
  have h100 : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨aE, haTE, pTE, seedE, haa, hseedE, hsmE, hclockE⟩ :=
    EventData.ObservedHistory.exists_seedSeq_hsmall_eventPrefix
      (K := K) (j := j) (t := t) (hjt := hjt) (htj := htj) (Hs := Hs) (hHs := hHs')
      (ts := ts) (σ := σ) (hσ := hσ') (TnK := Tn) (aK := aSeed) (haTK := haT)
      (hsTK := hsT) (hasK := has) (pTK := pT) (seedK := seedTrace) (r := 1)
      (hclockK := hclock) (hsmallK := hsm) (hhalf := hhalf)
  have hgoodE := EventData.ObservedHistory.hgood_seq_of_eventPrefix
    (K := K) (j := j) (t := t) (hjt := hjt) (htj := htj) (σ := σ) (y := yK)
    (Hs := Hs) (ts := ts) (ys := ys) (R := R)
    (TnK := Tn) (aK := aSeed) (haTK := haT) (hsTK := hsT) (hasK := has)
    (pTK := pT) (seedK := seedTrace) (TnE := ts) (aE := aE) (haTE := haTE)
    (hsTE := fun _ => le_rfl) (hasE := haTE) (pTE := pTE) (seedE := seedE)
    (eps := ε) (C1 := C1) (C2 := C2) (Cg := Cg) (Ct := Ctime) (L := L)
    (hHs := hHs') (hσ := hσ') (hys := hysK) (haa := haa) (hseed := hseedE) (hK := hgoodK)
  have hwinE := EventData.ObservedHistory.hwinE_of_clock (Hs := Hs) (ts := ts) (TnE := ts)
    (aE := aE) (R := R) (rX := 1 / 100) (hsTE := fun _ => le_rfl) (htop := fun _ => rfl)
    (hrX := h100) (hclock := hclockE) (hRlim := hRlim)
  have hscalE := EventData.ObservedHistory.scal_of_extendAt
    (H := H) (G := G) (s := s) (t := t) (y := yy)
    (hend := hend) (hGi := hGi) (hat := hat) (hts := hts) (Hs := Hs) (ts := ts) (ys := ys)
    (R := fun n => (G n).flow.scalar (t n) (yy n)) (hHs := rfl) (hts' := HEq.rfl) (hys := hys)
    (hRn := fun _ => rfl)
  have hRn : ∀ n, R n = (G n).flow.scalar (t n) (yy n) :=
    fun n => (hRdef n).trans ((EventData.ObservedHistory.metricScalarAt_eventPrefix_eq (K n) (j n) (hjt n)
      (htj n) (ts n) (σ n) (hσ' n) (ys n) (yK n) (hysK n)).symm.trans (hscalE n))
  have hσ1 : ∀ n, 1 ≤ (σ n : ℝ) := fun n => by
    linarith only [hhalf n, h1 n, hclock n]
  have hq0 : ∀ n : ℕ, 0 ≤ max ((n : ℝ) + 1) (Q n) := fun n =>
    (add_nonneg (Nat.cast_nonneg n) zero_le_one).trans (le_max_left _ _)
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
    hgoodE, hwinE, 1 / 100, hC2, h100, hsmE, hclockE, a₀K, fun n => (ha₀pos n).le, ?_, ?_,
    ?_, fun n e _ => rfl, hDmK, ?_, trivial⟩
  · intro B
    filter_upwards [hT₀K (max B 1) (lt_of_lt_of_le one_pos (le_max_right _ _))] with n hn
    have hB : B / R n ≤ max B 1 / R n :=
      div_le_div_of_nonneg_right (le_max_left _ _) (hRpos n).le
    rw [← hRn n]
    exact hn.trans (sub_le_sub_left hB (t n))
  · have hfun : (fun n => (G n).flow.scalar (t n) (yy n) * t n) = fun n => R n * t n :=
      funext fun n => by rw [hRn n]
    rw [hfun]
    exact tendsto_atTop_mono (fun n => le_mul_of_one_le_right (hRpos n).le (hσ1 n)) hRlim
  · intro n τ x
    exact (K n).inFixedHamiltonIveyRegion_eventPrefix (j n) (hjt n) (htj n)
      (EventData.ObservedHistory.hpin_kernel K recordsFK ha₀pos hHIK n) τ x
  · intro n
    have h1' : (1 : ℝ) ≤ aE n := (h1 n).trans (haa n)
    have hR1 : (1 : ℝ) ≤ R n := hR1all n
    exact one_le_mul_of_one_le_of_one_le hR1 h1'
  · intro n
    rw [hclockE n]
    exact hT₀Kσ n
  · intro n
    exact (K n).hfinX_of_eventPrefix (j n) (hjt n) (htj n) (Hs n) (hHs' n) (ts n) (σ n) (hσ' n)
      (ys n) (yK n) (hysK n) (Tn n) (aSeed n) (haT n) (hsT n) (has n) (pT n) (seedTrace n)
      (aE n) (haTE n) le_rfl (haTE n) (pTE n) (seedE n) (hseedE n) (hfinK n)

theorem block_of_residual {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R : ℕ → ℝ}
    {qK : ℕ → Surgery.Topology.CutoffParameters} {T₀K : ℕ → ℝ}
    (recK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n))
    (hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) < ((recK n i hi).static b).neck.scale)
    (hcanK : ∀ n i hi b, ((recK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (qK n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hord : ∀ n : ℕ, n + 2 ≤ (qK n).modelOrder)
    (hRdef : ∀ n, R n = metricScalarAt ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (σ n)) (σ n)) (y n))
    (hRpos : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    (hev : ∀ n, ∃ j : Fin (K n).eventCount, (K n).time j.castSucc < (σ n : ℝ) ∧
      (σ n : ℝ) < (K n).time j.succ)
    (hJ : rescaledHighScalarCapWindowResidual K σ y R qK T₀K) :
    depthExtensionBlock K σ y R := by
  choose j hjt htj using hev
  have hact : ∀ n, (K n).toHistory.activeStage (σ n) = (j n).castSucc := fun n =>
    DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.activeStage_eq_of_mem_slab (K n) (j n) (σ n) (hjt n).le (htj n)
  let yG : ∀ n, ((K n).stage (j n).castSucc).Carrier := fun n =>
    cast (congrArg (fun m => ((K n).stage m).Carrier) (hact n)) (y n)
  have hyG : ∀ n, HEq (y n) (yG n) := fun n => (cast_heq _ _).symm
  let Hs : ℕ → EventData.ObservedHistory.{u} := fun n =>
    ((K n).eventPrefix (j n) (σ n) (hjt n) (htj n)).toHistory
  let ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon := fun n =>
    ((K n).prefixAt (j n).castSucc).extendAtTime ((K n).prefixAt_time_last _)
      ((K n).toHistory.event (j n)).incoming ((K n).event_initial (j n)) (hjt n) (htj n)
  have hσ' : ∀ n, (ts n : ℝ) = σ n := fun _ => rfl
  have hidx : ∀ n, Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ (j n).castSucc.isLt))
      ((Hs n).activeStage (ts n)) = (K n).toHistory.activeStage (σ n) := fun n =>
    Fin.ext ((K n).eventPrefix_activeStage_val (j n) (hjt n) (htj n) (ts n) (σ n) (hσ' n))
  let ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier := fun n =>
    cast (congrArg (fun m => ((K n).stage m).Carrier) (hidx n)).symm (y n)
  have hysK : ∀ n, HEq (ys n) (y n) := fun n => cast_heq _ _
  have hys : ∀ n, HEq (ys n) (yG n) := fun n => (hysK n).trans (hyG n)
  have hHs' : ∀ n, Hs n = ((K n).eventPrefix (j n) (σ n) (hjt n) (htj n)).toHistory :=
    fun _ => rfl
  exact (hJ j hjt htj yG hyG ys hys).elim fun Ctime_e hJw =>
    hJw.elim fun phi_e hJw =>
    hJw.elim fun hphi_e hJw =>
    hJw.elim fun D_e hJw =>
    hJw.elim fun θcap_e hJw =>
    hJw.elim fun qcan_e hJw =>
    hJw.elim fun T₀_e hJw =>
    hJw.elim fun p_e hJw =>
    hJw.elim fun pF_e hJw =>
    hJw.elim fun δb_e hJw =>
    hJw.elim fun records_e hJw =>
    hJw.elim fun recordsF_e hJw =>
    hJw.elim fun a₀_e hJw =>
    hJw.elim fun hHI_e hJw =>
    hJw.elim fun hcan_e hJw =>
    hJw.elim fun hδF_e hJw =>
    hJw.elim fun hqcan_e hJw =>
    hJw.elim fun hpar_e hJw =>
    hJw.elim fun hscale_e hJw =>
    hJw.elim fun hbirthA_e hJw =>
    hJw.elim fun hθcap_e hJw =>
    hJw.elim fun hpinch_e hJw =>
    hJw.elim fun hslab_e hJw =>
    hJw.elim fun hderG_e hJw =>
    hJw.elim fun hnot_e hJw =>
    hJw.elim fun hT₀_e hJw =>
    hJw.elim fun hRt_e hJw =>
    hJw.elim fun eps_e hJw =>
    hJw.elim fun C1'_e hJw =>
    hJw.elim fun C2'_e hJw =>
    hJw.elim fun Cg_e hJw =>
    hJw.elim fun Ctime'_e hJw =>
    hJw.elim fun Tn_e hJw =>
    hJw.elim fun aSeed_e hJw =>
    hJw.elim fun haT_e hJw =>
    hJw.elim fun hsT_e hJw =>
    hJw.elim fun has_e hJw =>
    hJw.elim fun pT_e hJw =>
    hJw.elim fun seedTrace_e hJw =>
    hJw.elim fun L_e hJw =>
    hJw.elim fun hL_e hJw =>
    hJw.elim fun hgood_e hJw =>
    hJw.elim fun hwin_e hJw =>
    hJw.elim fun r_e hJw =>
    hJw.elim fun hC2_e hJw =>
    hJw.elim fun hr_e hJw =>
    hJw.elim fun hsmall_e hJw =>
    hJw.elim fun hclock_e hJw =>
    hJw.elim fun a₀X_e hJw =>
    hJw.elim fun ha₀X_e hJw =>
    hJw.elim fun hpinX_e hJw =>
    hJw.elim fun hRa_e hJw =>
    hJw.elim fun hT₀X_e hJw =>
    hJw.elim fun hOldX_e hJw =>
    hJw.elim fun hDmX_e hJw =>
    hJw.elim fun hfinX_e hJw =>
    by
      have hscalE := EventData.ObservedHistory.scal_of_extendAt
        (H := fun n => (K n).prefixAt (j n).castSucc)
        (G := fun n => ((K n).toHistory.event (j n)).incoming) (s := fun n => (K n).time (j n).succ)
        (y := yG) (fun n => (K n).prefixAt_time_last _) (fun n => (K n).event_initial (j n)) hjt htj
        Hs ts ys (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n)) rfl
        HEq.rfl hys (fun _ => rfl)
      have hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n) :=
        fun n => (hRdef n).trans ((EventData.ObservedHistory.metricScalarAt_eventPrefix_eq (K n) (j n) (hjt n)
          (htj n) (ts n) (σ n) (hσ' n) (ys n) (y n) (hysK n)).symm.trans (hscalE n))
      have hsepT_b := EventData.ObservedHistory.hsepT_eventPrefix_of_drvSep hr_e
        K j (fun n => (σ n : ℝ)) hjt htj σ R (hRlim.eventually_ge_atTop 1) ts hσ' recK hsep
      exact EventData.ObservedHistory.exists_isTracedRegion_and_depthExtendable_of_firstExit_ceiling
        (H := fun n => (K n).prefixAt (j n).castSucc)
        (G := fun n => ((K n).toHistory.event (j n)).incoming) (s := fun n => (K n).time (j n).succ)
        (t := fun n => (σ n : ℝ)) (y := yG)
        (Ctime := Ctime_e) (phi := phi_e) (hphi := hphi_e) (D := D_e) (θcap := θcap_e) (qcan := qcan_e)
        (T₀ := T₀_e) (p := p_e) (pF := pF_e) (δb := δb_e) (records := records_e)
        (recordsF := recordsF_e) (a₀ := a₀_e) (hHI := hHI_e) (hcan := hcan_e) (hδF := hδF_e)
        (hqcan := hqcan_e) (hpar := hpar_e) (hscale := hscale_e) (hbirthA := hbirthA_e)
        (hθcap := hθcap_e) (hpinch := hpinch_e) (hslab := hslab_e) (hderG := hderG_e) (hnot := hnot_e)
        (hT₀ := hT₀_e) (hRt := hRt_e) (eps := eps_e) (C1' := C1'_e) (C2' := C2'_e) (Cg := Cg_e)
        (Ctime' := Ctime'_e) (Tn := Tn_e) (aSeed := aSeed_e) (haT := haT_e) (hsT := hsT_e)
        (has := has_e) (pT := pT_e) (seedTrace := seedTrace_e) (L := L_e) (hL := hL_e)
        (hgood := hgood_e) (hwin := hwin_e) (r := r_e) (hC2 := hC2_e) (hr := hr_e) (hsmall := hsmall_e)
        (hclock := hclock_e) (a₀X := a₀X_e) (ha₀X := ha₀X_e) (hpinX := hpinX_e) (hRa := hRa_e)
        (qX := qK) (T₀X := T₀K) (hT₀X := hT₀X_e)
        (recordsX := fun n => (K n).eventPrefixRecords (j n) (hjt n) (htj n) (recK n))
        (hOldX := hOldX_e)
        (hcanX := fun n => (K n).eventPrefixRecords_hcan (j n) (hjt n) (htj n) (recK n) (hcanK n))
        (hDmX := hDmX_e) (haccX := hacc) (hmX := fun n => (Nat.le_add_left 2 n).trans (hord n))
        (hsepT := hsepT_b)
        (hfinX := hfinX_e)
        (fun n => (K n).prefixAt_time_last _) (fun n => (K n).event_initial (j n)) hjt htj
        Hs ts ys R rfl HEq.rfl hys hRn hRpos hRlim
        K j (fun n => (σ n : ℝ)) hjt htj hHs' σ y hσ' hysK

theorem block_of_tail {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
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
    (hhalf : ∀ᶠ n in atTop, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ σ n)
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
    (hRpos : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop) (hR1 : ∀ᶠ n in atTop, 1 ≤ R n)
    (hfinK : ∀ n, riemannianEDistOf ((K n).toHistory.stageMetric
        ((K n).toHistory.activeStage (σ n)) (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (yK n) ≠ ⊤)
    (hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale)
    (hev : ∀ n, ∃ j : Fin (K n).eventCount, (K n).time j.castSucc < (σ n : ℝ) ∧
      (σ n : ℝ) < (K n).time j.succ)
    (ha₀ : ∀ n, 0 < a₀K n) (hT₀X : ∀ᶠ n in atTop, T₀K n ≤ (σ n : ℝ) - (1 / 100 : ℝ) ^ 2)
    (h3 : pointwiseCapWindowAvoidanceResidual K σ yK qK T₀K recordsK) :
    depthExtensionBlock K σ yK R := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hT₀X.and (hR1.and hhalf))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)
  have hNd : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < ((N₀ + N₁ : ℕ) : ℝ) := by
    have : (N₀ : ℝ) ≤ ((N₀ + N₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N₀ N₁
    linarith
  have hJ2 := residual_shift_of_pointwise (a₀K := a₀K) (N₀ + N₁) hNd hrad ha₀
    (fun n => (hN₁ (n + (N₀ + N₁)) (by omega)).1) h3
  have hJ := residual_of_event_prefix (K := fun n => K (n + (N₀ + N₁)))
    (σ := fun n => σ (n + (N₀ + N₁))) (yK := fun n => yK (n + (N₀ + N₁)))
    (R := fun n => R (n + (N₀ + N₁))) (Ctime := Ctime) (ε := ε) (C1 := C1) (C2 := C2) (Cg := Cg)
    hC2 (qK := fun n => qK (n + (N₀ + N₁))) (T₀K := fun n => T₀K (n + (N₀ + N₁)))
    (recordsK := fun n => recordsK (n + (N₀ + N₁)))
    (fun n => hcanK (n + (N₀ + N₁)))
    (fun n => (hacc (n + (N₀ + N₁))).trans (DifferentialGeometry.Analysis.Estimates.one_div_natCast_add_add_one_le n (N₀ + N₁)))
    (fun n => (DifferentialGeometry.Analysis.Estimates.natCast_add_one_le_add n (N₀ + N₁)).trans (hrad (n + (N₀ + N₁))))
    (fun n => le_trans (by omega) (hord (n + (N₀ + N₁))))
    (fun T hT => (Filter.eventually_atTop_add_nat_iff (N₀ + N₁)).2 (hT₀K T hT))
    (pF := fun n => pF (n + (N₀ + N₁))) (fun n => recordsFK (n + (N₀ + N₁)))
    (fun n i hi => (hδFK (n + (N₀ + N₁)) i hi).trans (DifferentialGeometry.Analysis.Estimates.one_div_natCast_add_add_one_le n (N₀ + N₁)))
    hphi (Q := fun n => Q (n + (N₀ + N₁))) (a₀K := fun n => a₀K (n + (N₀ + N₁)))
    (fun n => hHIK (n + (N₀ + N₁)))
    (fun n i hi b => (DifferentialGeometry.Analysis.Estimates.natCast_add_one_mul_max_le_add n (N₀ + N₁) (Q (n + (N₀ + N₁)))).trans
      (hscaleK (n + (N₀ + N₁)) i hi b))
    ((Filter.eventually_atTop_add_nat_iff (N₀ + N₁)).2 hbirthAK) (fun n => hpinchK (n + (N₀ + N₁)))
    (fun n => Tn (n + (N₀ + N₁))) (fun n => aSeed (n + (N₀ + N₁))) (fun n => haT (n + (N₀ + N₁)))
    (fun n => hsT (n + (N₀ + N₁))) (fun n => has (n + (N₀ + N₁))) (fun n => pT (n + (N₀ + N₁)))
    (fun n => seedTrace (n + (N₀ + N₁))) (fun n => hslabT (n + (N₀ + N₁)))
    (fun n => hclock (n + (N₀ + N₁))) (fun n => h1 (n + (N₀ + N₁)))
    (fun n => hsm (n + (N₀ + N₁))) (fun n => (hN₁ (n + (N₀ + N₁)) (by omega)).2.2)
    (L := fun n => L (n + (N₀ + N₁))) (hL.comp (tendsto_add_atTop_nat (N₀ + N₁)))
    (fun n => hgoodK (n + (N₀ + N₁))) (fun n => hRdef (n + (N₀ + N₁)))
    (fun n => hRpos (n + (N₀ + N₁)))
    (hRlim.comp (tendsto_add_atTop_nat (N₀ + N₁)))
    (fun n => (hN₁ (n + (N₀ + N₁)) (by omega)).2.1)
    (fun n => hfinK (n + (N₀ + N₁))) hJ2
  exact j10Blk_of_shift (N₀ + N₁) (block_of_residual (fun n => recordsK (n + (N₀ + N₁)))
    (fun T hT C hC => (Filter.eventually_atTop_add_nat_iff (N₀ + N₁)).2 (hsep T hT C hC))
    (fun n => hcanK (n + (N₀ + N₁)))
    (fun n => (hacc (n + (N₀ + N₁))).trans (DifferentialGeometry.Analysis.Estimates.one_div_natCast_add_add_one_le n (N₀ + N₁)))
    (fun n => le_trans (by omega) (hord (n + (N₀ + N₁))))
    (fun n => hRdef (n + (N₀ + N₁))) (fun n => hRpos (n + (N₀ + N₁)))
    (hRlim.comp (tendsto_add_atTop_nat (N₀ + N₁)))
    (fun n => hev (n + (N₀ + N₁))) hJ)

end DifferentialGeometry.RicciFlow.LongTime
end

end x_descaf_design_110_20


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def centerScalar (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    (t : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (y' : ∀ n, ((K n).toHistory.stageAt (t n)).Carrier) (n : ℕ) : ℝ :=
  metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (t n)) (t n)) (y' n)

theorem traced_region_and_depth_extendable_of_center_scalar {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {Ctime : ℝ≥0} {ε C1 C2 : ℝ} (hC2 : 0 ≤ C2)
    {qK : ℕ → Surgery.Topology.CutoffParameters} {T₀K : ℕ → ℝ}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n)}
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (qK n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (qK n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (qK n).modelOrder)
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
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (hslabT : ∀ n (i : Fin (K n).eventCount),
      ((K n).toHistory.event i).incoming.DerivativeBoundBefore Ctime (Q n)
        (min ((K n).time i.succ) (Tn n : ℝ)))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - 1 ^ 2) (h1 : ∀ n, 1 ≤ (aSeed n : ℝ))
    (hsm : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) 1)
    (σ t : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (y' : ∀ n, ((K n).toHistory.stageAt (t n)).Carrier) {R : ℕ → ℝ} {L : ℕ → ℝ}
    (hsT : ∀ n, σ n ≤ Tn n) (hat : ∀ n, aSeed n ≤ t n) (hts : ∀ n, t n ≤ σ n)
    (hRpos : ∀ n, 0 < R n) (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) (hL : Tendsto L atTop atTop)
    (i : ∀ n, Fin (K n).eventCount)
    (hslab : ∀ n, (K n).time (i n).castSucc < (t n : ℝ) ∧ (t n : ℝ) < (K n).time (i n).succ)
    (hclose : ∀ n, (σ n : ℝ) - t n ≤ 1 / R n)
    (hcmp : ∀ n, centerScalar K t y' n < 2 * R n)
    (hcmpL : ∀ n, R n / 2 < centerScalar K t y' n)
    (hTnS : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ (σ n : ℝ) - T / R n)
    (hgood' : ∀ n, ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v)
      (hvt : v ≤ t n), (t n : ℝ) - (L n - 2) ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((K n).toHistory.stageAt v).Carrier,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
              ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvt.trans ((hts n).trans (hsT n))))) z ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (t n)) (t n))
              ((seedTrace n).point ((K n).toHistory.activeStage (t n))
                ((K n).toHistory.activeStage_mono (hat n))
                ((K n).toHistory.activeStage_mono ((hts n).trans (hsT n)))) (y' n) +
            ENNReal.ofReal ((L n - 2) / Real.sqrt (R n)) →
        4 * R n ≤ metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) z →
        (K n).toHistory.HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z)
    (hfinK : ∀ n, riemannianEDistOf ((K n).toHistory.stageMetric
        ((K n).toHistory.activeStage (t n)) (t n))
        ((seedTrace n).point ((K n).toHistory.activeStage (t n))
          ((K n).toHistory.activeStage_mono (hat n))
          ((K n).toHistory.activeStage_mono ((hts n).trans (hsT n)))) (y' n) ≠ ⊤)
    (hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (j : Fin (K n).eventCount) (hj : T₀K n ≤ (K n).time j.succ) b,
        (σ n : ℝ) - T / R n < (K n).time j.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) < ((recordsK n j hj).static b).neck.scale)
    (hT₀K : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀K n ≤ (σ n : ℝ) - T / R n)
    (ha₀ : ∀ n, 0 < a₀K n) (hT₀X : ∀ᶠ n in atTop, T₀K n ≤ (t n : ℝ) - (1 / 100 : ℝ) ^ 2)
    (h3 : pointwiseCapWindowAvoidanceResidual K t y' qK T₀K recordsK) :
    depthExtensionBlock K t y' (centerScalar K t y') := by
  have hRcpos : ∀ n, 0 < centerScalar K t y' n := fun n =>
    lt_trans (half_pos (hRpos n)) (hcmpL n)
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hRr n]) tendsto_natCast_atTop_atTop
  have hRclim : Tendsto (centerScalar K t y') atTop atTop :=
    tendsto_atTop_mono (fun n => (hcmpL n).le) (hRlim.atTop_div_const (by norm_num))
  have hdiv : ∀ n (T : ℝ), 0 < T → T / centerScalar K t y' n ≤ 2 * T / R n := by
    intro n T hT
    rw [div_le_div_iff₀ (hRcpos n) (hRpos n)]
    have := hcmpL n
    nlinarith [mul_pos hT (hRpos n)]
  have hsepc : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (j : Fin (K n).eventCount) (hj : T₀K n ≤ (K n).time j.succ) b,
        (t n : ℝ) - T / centerScalar K t y' n < (K n).time j.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * centerScalar K t y' n) <
          ((recordsK n j hj).static b).neck.scale := by
    intro T hT C hC
    filter_upwards [hsep (2 * T + 1) (by linarith) (2 * C) (by linarith)] with n hn j hj b hlt
    refine lt_of_le_of_lt ?_ (hn j hj b ?_)
    · refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (by norm_num)
      calc C * centerScalar K t y' n ≤ C * (2 * R n) :=
            mul_le_mul_of_nonneg_left (hcmp n).le hC
        _ = 2 * C * R n := by ring
    · have h2 := hdiv n T hT
      have h3' := hclose n
      have h4 : (2 * T + 1) / R n = 2 * T / R n + 1 / R n := add_div _ _ _
      linarith
  have hT₀Kc : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      T₀K n ≤ (t n : ℝ) - T / centerScalar K t y' n := by
    intro T hT
    filter_upwards [hT₀K (2 * T + 1) (by linarith)] with n hn
    have h2 := hdiv n T hT
    have h3' := hclose n
    have h4 : (2 * T + 1) / R n = 2 * T / R n + 1 / R n := add_div _ _ _
    linarith
  have hhalf : ∀ᶠ n in atTop, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ t n := by
    filter_upwards [hTnS 1 one_pos] with n hn
    have h3' := hclose n
    linarith
  obtain ⟨LJ, hLJ⟩ : ∃ LJ : ℕ → ℝ, ∀ m, LJ m = max (L m - 2) 0 / Real.sqrt 2 :=
    ⟨_, fun _ => rfl⟩
  have hLJlim : Tendsto LJ atTop atTop := by
    have h1' : Tendsto (fun m => L m - 2) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2 : ℝ) hL
    have h2' : Tendsto (fun m => max (L m - 2) 0) atTop atTop :=
      tendsto_atTop_mono (fun m => le_max_left _ _) h1'
    have h3' := h2'.atTop_div_const (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
    exact h3'.congr (fun m => (hLJ m).symm)
  have hgoodK : ∀ n, ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v)
      (hvs : v ≤ t n), (t n : ℝ) - LJ n ^ 2 / centerScalar K t y' n ≤ (v : ℝ) →
      ∀ z : ((K n).toHistory.stageAt v).Carrier,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
              ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans ((hts n).trans (hsT n))))) z ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (t n)) (t n))
              ((seedTrace n).point ((K n).toHistory.activeStage (t n))
                ((K n).toHistory.activeStage_mono (hat n))
                ((K n).toHistory.activeStage_mono ((hts n).trans (hsT n)))) (y' n) +
            ENNReal.ofReal (LJ n / Real.sqrt (centerScalar K t y' n)) →
        (8 : ℝ) * centerScalar K t y' n ≤
          metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) z →
        (K n).toHistory.HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z := by
    intro n v hav hvs hwin z hd hsc
    have hRn := hRpos n
    have hcn := hcmp n
    have hcl := hcmpL n
    have hRcn := hRcpos n
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hwin' : (t n : ℝ) - (L n - 2) ^ 2 / R n ≤ (v : ℝ) := by
      refine le_trans ?_ hwin
      have hm : (max (L n - 2) 0) ^ 2 ≤ (L n - 2) ^ 2 := by
        rcases le_total (L n - 2) 0 with h | h
        · rw [max_eq_right h]; nlinarith [sq_nonneg (L n - 2)]
        · rw [max_eq_left h]
      have hq : LJ n ^ 2 = (max (L n - 2) 0) ^ 2 / 2 := by
        rw [hLJ n, div_pow, hs2]
      have key : LJ n ^ 2 / centerScalar K t y' n ≤ (L n - 2) ^ 2 / R n := by
        rw [hq, div_div, div_le_div_iff₀ (by positivity) hRn]
        nlinarith [mul_le_mul_of_nonneg_right hm hRn.le,
          mul_nonneg (sq_nonneg (L n - 2)) (sub_nonneg.2 hcl.le)]
      linarith
    have hdist : ENNReal.ofReal (LJ n / Real.sqrt (centerScalar K t y' n)) ≤
        ENNReal.ofReal ((L n - 2) / Real.sqrt (R n)) := by
      rw [hLJ n]
      rcases le_total (L n - 2) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hRn)]
        have hsq : Real.sqrt (R n) ≤ Real.sqrt 2 * Real.sqrt (centerScalar K t y' n) := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith)
        exact mul_le_mul_of_nonneg_left hsq h
    refine hgood' n v hav hvs hwin' z (le_trans hd (add_le_add le_rfl hdist)) (by linarith)
  exact block_of_tail (σ := t) (yK := y') (R := centerScalar K t y') (Ctime := Ctime)
    (ε := ε) (C1 := C1) (C2 := C2) (Cg := 8) hC2 hcanK hacc hrad hord hT₀Kc recordsFK hδFK hphi
    hHIK hscaleK hbirthAK hpinchK Tn aSeed haT (fun n => (hts n).trans (hsT n)) hat pT seedTrace
    hslabT hclock h1 hsm hhalf (L := LJ) hLJlim hgoodK (fun _ => rfl) hRcpos hRclim
    (hRclim.eventually_ge_atTop 1) hfinK hsepc (fun n => ⟨i n, hslab n⟩) ha₀ hT₀X h3

theorem driver_block_of_center_scalar {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    (t : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (y' : ∀ n, ((K n).toHistory.stageAt (t n)).Carrier) {R : ℕ → ℝ}
    (hReq : ∀ n, R n = centerScalar K t y' n)
    (h : depthExtensionBlock K t y' (centerScalar K t y')) :
    depthExtensionBlock K t y' R := by
  have hfun : R = centerScalar K t y' := funext hReq
  rw [hfun]
  exact h

end DifferentialGeometry.RicciFlow.LongTime
