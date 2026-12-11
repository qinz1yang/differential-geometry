module

public import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
public import DifferentialGeometry.Analysis.Real.Inequalities
public import DifferentialGeometry.Topology.Filter.AtTop
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowAvoidanceResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowPrefixTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedEventWindowDriverResidualRates

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (DepthExtendable)

def depthExtensionBlock (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier) (R : ℕ → ℝ) : Prop :=
  ∃ (Cst : ℝ≥0),
    (∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((K n).toHistory.stageMetric
            ((K n).toHistory.activeStage (σ n)) (σ n)) (yK n) (A / Real.sqrt (R n)),
          metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            z ≤ Q * R n) →
        (K n).toHistory.isTracedRegion (σ n) (yK n) (A / Real.sqrt (R n)) (T / R n) (Kc * R n)) ∧
    (∀ σs : ℕ → ℕ, StrictMono σs → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
      (∀ T : ℝ, 0 < T → T < Tstar → DepthExtendable (fun n => (K n).toHistory) σ yK R σs T) →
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
      DepthExtendable (fun n => (K n).toHistory) σ yK R σs
        (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1))))

theorem j10Blk_of_shift {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier} {R : ℕ → ℝ} (N : ℕ)
    (h : depthExtensionBlock (fun n => K (n + N)) (fun n => σ (n + N)) (fun n => yK (n + N))
      (fun n => R (n + N))) :
    depthExtensionBlock K σ yK R := by
  obtain ⟨Cst, hsurv, hext⟩ := h
  refine ⟨Cst, fun A T Q hA hT hQ hCQ => ?_, fun σs hσs Tstar M hTs hM hDE hcur => ?_⟩
  · obtain ⟨Kc, hKc, hev⟩ := hsurv A T Q hA hT hQ hCQ
    exact ⟨Kc, hKc, (Filter.eventually_atTop_add_nat_iff (P := fun n =>
      (∀ z ∈ riemannianBallOf ((K n).toHistory.stageMetric
          ((K n).toHistory.activeStage (σ n)) (σ n)) (yK n) (A / Real.sqrt (R n)),
        metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          z ≤ Q * R n) →
      (K n).toHistory.isTracedRegion (σ n) (yK n) (A / Real.sqrt (R n)) (T / R n) (Kc * R n))
      N).mp hev⟩
  · have hge : ∀ i, N ≤ σs (i + N) := fun i => le_trans (Nat.le_add_left N i) (hσs.id_le (i + N))
    obtain ⟨σs', hσs'⟩ : ∃ f : ℕ → ℕ, ∀ i, f i = σs (i + N) - N := ⟨_, fun _ => rfl⟩
    have hidx : ∀ i, σs' i + N = σs (i + N) := fun i => by
      rw [hσs' i]
      exact Nat.sub_add_cancel (hge i)
    have hmono : StrictMono σs' := fun a b hab => by
      have h1 := hσs (by omega : a + N < b + N)
      have h2 := hidx a
      have h3 := hidx b
      omega
    have keyT : ∀ (A T Kc : ℝ) (m m' : ℕ), m = m' →
        (K m).toHistory.isTracedRegion (σ m) (yK m) (A / Real.sqrt (R m)) (T / R m) (Kc * R m) →
        (K m').toHistory.isTracedRegion (σ m') (yK m') (A / Real.sqrt (R m')) (T / R m')
          (Kc * R m') := by
      rintro A T Kc m _ rfl hm
      exact hm
    have hDE' : ∀ T : ℝ, 0 < T → T < Tstar →
        DepthExtendable (fun n => (K (n + N)).toHistory) (fun n => σ (n + N))
          (fun n => yK (n + N)) (fun n => R (n + N)) σs' T := by
      intro T hT hTT A hA
      obtain ⟨Kc, hKc, hev⟩ := hDE T hT hTT A hA
      refine ⟨Kc, hKc, ?_⟩
      filter_upwards [(Filter.eventually_atTop_add_nat_iff N).2 hev] with i hi
      exact keyT A T Kc _ _ (hidx i).symm hi
    have keyC : ∀ (T' A : ℝ) (m m' : ℕ), m = m' →
        (∀ x ∈ riemannianBallOf ((K m).toHistory.stageMetric
            ((K m).toHistory.activeStage (σ m)) (σ m)) (yK m) (A / Real.sqrt (R m)),
          ∀ (w : Icc (0 : ℝ) (K m).toHistory.horizon), (w : ℝ) = σ m - T' / R m →
          ∀ (hwt : w ≤ σ m)
            (Bt : Surgery.Topology.BackwardPointTrace (K m).toHistory ((K m).toHistory.activeStage w)
              ((K m).toHistory.activeStage (σ m)) ((K m).toHistory.activeStage_mono hwt) x),
            metricScalarAt ((K m).toHistory.stageMetric ((K m).toHistory.activeStage w) w)
              (Bt.point ((K m).toHistory.activeStage w) le_rfl
                ((K m).toHistory.activeStage_mono hwt)) ≤ M * R m) →
        (∀ x ∈ riemannianBallOf ((K m').toHistory.stageMetric
            ((K m').toHistory.activeStage (σ m')) (σ m')) (yK m') (A / Real.sqrt (R m')),
          ∀ (w : Icc (0 : ℝ) (K m').toHistory.horizon), (w : ℝ) = σ m' - T' / R m' →
          ∀ (hwt : w ≤ σ m')
            (Bt : Surgery.Topology.BackwardPointTrace (K m').toHistory ((K m').toHistory.activeStage w)
              ((K m').toHistory.activeStage (σ m')) ((K m').toHistory.activeStage_mono hwt) x),
            metricScalarAt ((K m').toHistory.stageMetric ((K m').toHistory.activeStage w) w)
              (Bt.point ((K m').toHistory.activeStage w) le_rfl
                ((K m').toHistory.activeStage_mono hwt)) ≤ M * R m') := by
      rintro T' A m _ rfl hm
      exact hm
    have hcur' := fun (T' : ℝ) (hT' : 0 < T') (hTT : T' < Tstar) (A : ℝ) (hA : 0 < A) =>
      ((Filter.eventually_atTop_add_nat_iff N).2 (hcur T' hT' hTT A hA)).mono fun i hi =>
        keyC T' A _ _ (hidx i).symm hi
    have hfin := hext σs' hmono Tstar M hTs hM hDE' hcur'
    intro A hA
    obtain ⟨Kc, hKc, hev⟩ := hfin A hA
    refine ⟨Kc, hKc, ?_⟩
    refine (Filter.eventually_atTop_add_nat_iff (P := fun i => (K (σs i)).toHistory.isTracedRegion (σ (σs i))
      (yK (σs i)) (A / Real.sqrt (R (σs i)))
      ((Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1))) / R (σs i)) (Kc * R (σs i))) N).mp ?_
    exact hev.mono fun i hi => keyT A _ Kc _ _ (hidx i) hi

def pointwiseCapWindowAvoidanceResidual (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier)
    (qK : ℕ → Surgery.Topology.CutoffParameters) (T₀K : ℕ → ℝ)
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n)) : Prop :=
  ∀ (n : ℕ) (jn : Fin (K n).eventCount) (_hjt : (K n).time jn.castSucc < (σ n : ℝ))
    (_htj : (σ n : ℝ) < (K n).time jn.succ) (yG : ((K n).stage jn.castSucc).Carrier),
    HEq (yK n) yG →
    ¬ ∃ (i : Fin ((K n).prefixAt jn.castSucc).eventCount)
      (hi : T₀K n ≤ ((K n).prefixAt jn.castSucc).time i.succ)
      (hl : i.succ ≤ Fin.last ((K n).prefixAt jn.castSucc).eventCount)
      (A : Surgery.Topology.BackwardPointTrace ((K n).prefixAt jn.castSucc).toHistory i.succ
        (Fin.last ((K n).prefixAt jn.castSucc).eventCount) hl yG)
      (b : (((K n).prefixAt jn.castSucc).toHistory.event i).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (qK n).modelRadius),
      A.point i.succ le_rfl hl =
          (((K n).prefixLateRecords jn.castSucc (recordsK n) i hi).static b).window x ∧
        ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
        (σ n : ℝ) - ((K n).prefixAt jn.castSucc).time i.succ ≤
          (1 - 1 / ((n : ℝ) + 2)) *
            ((((K n).prefixLateRecords jn.castSucc (recordsK n) i hi).static b).neck.scale)⁻¹

theorem residual_of_pointwise {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier}
    {qK : ℕ → Surgery.Topology.CutoffParameters} {T₀K : ℕ → ℝ}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n)} {a₀K : ℕ → ℝ}
    (ha₀ : ∀ n, 0 < a₀K n) (hDm : ∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (qK n).modelRadius)
    (hT₀X : ∀ n, T₀K n ≤ (σ n : ℝ) - (1 / 100 : ℝ) ^ 2)
    (h3 : pointwiseCapWindowAvoidanceResidual K σ yK qK T₀K recordsK) :
    capWindowAvoidanceResidual K σ yK qK T₀K recordsK a₀K :=
  ⟨ha₀, hDm, hT₀X, fun j hjt htj yG hyG n => h3 n (j n) (hjt n) (htj n) (yG n) (hyG n)⟩

theorem residual_shift_of_pointwise {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier}
    {qK : ℕ → Surgery.Topology.CutoffParameters} {T₀K : ℕ → ℝ}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n)} {a₀K : ℕ → ℝ} (N : ℕ)
    (hN : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (N : ℝ))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (qK n).modelRadius)
    (ha₀ : ∀ n, 0 < a₀K n) (hT₀X : ∀ n, T₀K (n + N) ≤ (σ (n + N) : ℝ) - (1 / 100 : ℝ) ^ 2)
    (h3 : pointwiseCapWindowAvoidanceResidual K σ yK qK T₀K recordsK) :
    capWindowAvoidanceResidual (fun n => K (n + N)) (fun n => σ (n + N)) (fun n => yK (n + N))
      (fun n => qK (n + N)) (fun n => T₀K (n + N)) (fun n => recordsK (n + N))
      (fun n => a₀K (n + N)) := by
  refine ⟨fun n => ha₀ (n + N), fun n => ?_, hT₀X, fun j hjt htj yG hyG n => ?_⟩
  · have h1 : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
    have h2 := hrad (n + N)
    linarith
  · exact Surgery.Topology.RetainedCoreHistory.capNot_mono ((K (n + N)).prefixAt (j n).castSucc) (Fin.last _)
      ((K (n + N)).prefixLateRecords (j n).castSucc (recordsK (n + N))) (yG n)
      (DifferentialGeometry.Analysis.Estimates.natCast_add_one_le_add n N) (DifferentialGeometry.Analysis.Real.one_sub_inv_le_one_sub_inv_add n N) (h3 (n + N) (j n) (hjt n) (htj n) (yG n) (hyG n))

theorem trace_depth_block_of_residual_estimate {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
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
    (hRpos : ∀ n, 0 < R n) (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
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
      have hRlim : Tendsto R atTop atTop :=
        tendsto_atTop_mono hRr (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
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

theorem j10Blk_of_tail {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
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
    (hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale)
    (hev : ∀ n, ∃ j : Fin (K n).eventCount, (K n).time j.castSucc < (σ n : ℝ) ∧
      (σ n : ℝ) < (K n).time j.succ)
    (ha₀ : ∀ n, 0 < a₀K n) (hT₀X : ∀ᶠ n in atTop, T₀K n ≤ (σ n : ℝ) - (1 / 100 : ℝ) ^ 2)
    (h3 : pointwiseCapWindowAvoidanceResidual K σ yK qK T₀K recordsK) :
    depthExtensionBlock K σ yK R := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hT₀X
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)
  have hNd : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < ((N₀ + N₁ : ℕ) : ℝ) := by
    have : (N₀ : ℝ) ≤ ((N₀ + N₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N₀ N₁
    linarith
  have hJ2 := residual_shift_of_pointwise (a₀K := a₀K) (N₀ + N₁) hNd hrad ha₀
    (fun n => hN₁ (n + (N₀ + N₁)) (by omega)) h3
  have hJ := rescaled_high_scalar_cap_window_residual_of_cap_window_avoidance (K := fun n => K (n + (N₀ + N₁)))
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
    (fun n => hsm (n + (N₀ + N₁))) (fun n => hhalf (n + (N₀ + N₁)))
    (L := fun n => L (n + (N₀ + N₁))) (hL.comp (tendsto_add_atTop_nat (N₀ + N₁)))
    (fun n => hgoodK (n + (N₀ + N₁))) (fun n => hRdef (n + (N₀ + N₁)))
    (fun n => hRpos (n + (N₀ + N₁)))
    (fun n => (DifferentialGeometry.Analysis.Estimates.natCast_add_one_le_add n (N₀ + N₁)).trans (hRr (n + (N₀ + N₁))))
    (fun n => hfinK (n + (N₀ + N₁))) hJ2
  exact j10Blk_of_shift (N₀ + N₁) (trace_depth_block_of_residual_estimate (fun n => recordsK (n + (N₀ + N₁)))
    (fun T hT C hC => (Filter.eventually_atTop_add_nat_iff (N₀ + N₁)).2 (hsep T hT C hC))
    (fun n => hcanK (n + (N₀ + N₁)))
    (fun n => (hacc (n + (N₀ + N₁))).trans (DifferentialGeometry.Analysis.Estimates.one_div_natCast_add_add_one_le n (N₀ + N₁)))
    (fun n => le_trans (by omega) (hord (n + (N₀ + N₁))))
    (fun n => hRdef (n + (N₀ + N₁))) (fun n => hRpos (n + (N₀ + N₁)))
    (fun n => (DifferentialGeometry.Analysis.Estimates.natCast_add_one_le_add n (N₀ + N₁)).trans (hRr (n + (N₀ + N₁))))
    (fun n => hev (n + (N₀ + N₁))) hJ)


def TailShiftDriverResidualEstimate {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
          (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          (∀ k, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ σ k - L k ^ 2 / R k) →
          (∀ k, y k ∈ riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
            ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
              ((Kh k).activeStage_mono (hsT k))) ((A + 1) * 1)) →
          (∀ᶠ k in atTop,
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                  ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3) * 1)) →
          (∀ k, ∃ j : Fin (Kh k).eventCount, (Kh k).time j.castSucc < (σ k : ℝ) ∧
          (σ k : ℝ) < (Kh k).time j.succ) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        ∃ (qK : ℕ → Surgery.Topology.CutoffParameters) (T₀K : ℕ → ℝ)
          (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n)),
          (∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
            ∀ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ) b,
              (σ n : ℝ) - T / R n < (K n).time i.succ →
              2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) <
                ((recordsK n i hi).static b).neck.scale) ∧
          (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀K n ≤ (σ n : ℝ) - T / R n) ∧
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) ∧
          (∀ n : ℕ, (qK n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) ∧
          (∀ n : ℕ, (n : ℝ) + 1 ≤ (qK n).modelRadius) ∧
          (∀ n : ℕ, n + 2 ≤ (qK n).modelOrder) ∧
          ∃ (r₀ w : ℝ), 0 < r₀ ∧ 0 < w ∧
          (∀ᶠ n in atTop,
              ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
                Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt (σ n)).Carrier
                  ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                  (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
                    (r₀ / Real.sqrt (R n)))) ∧
          ∃ (Phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
          (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
              ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
                  (D / Real.sqrt (R n)),
              ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
              ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
                ((Kh n).activeStage_mono hvt) x,
                curvatureOperatorLowerBoundAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
                  (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt))
                  (metricAlgebraicCurvatureTensorAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
                    (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)))
                  (Phi (metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
                    (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt))))) ∧
          ∃ (κU : ℝ) (phi : ℝ → ℝ), 0 < κU ∧ DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧
          ∃ (Q a₀K : ℕ → ℝ),
          (∀ n, a₀K n = a₀ / c n) ∧
          (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀K n) x ∧
            -3 / a₀K n ≤ metricScalarAt ((K n).initialMetric 0) x) ∧
          (∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
            (q.rescale (c n) (hc n)).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) ∧
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
            ((recordsK n i hi).static b).neck.scale) ∧
          (∀ᶠ n in atTop, ∀ i hi b,
            1 ≤ a₀K n * ((recordsK n i hi).static b).neck.scale) ∧
          (∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
            ((K n).toHistory.event i).incoming.flow
            (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀K n)) phi) ∧
          pointwiseCapWindowAvoidanceResidual K σ y qK T₀K recordsK ∧
          (∀ᶠ n in atTop, T₀K n ≤ (σ n : ℝ) - (1 / 100 : ℝ) ^ 2) ∧
          (∀ n, (K n).EventSlabsDerivative Ctime (Q n) (Fin.last (K n).eventCount)) ∧
          (∃ (hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon)
            (G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
              ((K n).time (Fin.last (K n).eventCount)) (K n).horizon),
            (∀ n, G n = ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl) ∧
            (∀ n, Perelman.PhiAlmostNonnegative (G n).flow
            (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀K n)) phi) ∧
            (∀ n, (G n).DerivativeBoundBefore Ctime (Q n) (K n).horizon)) ∧
          (∀ᶠ n in atTop, ∀ (j : Fin (Kh n).eventCount) (c : ((Kh n).stage j.castSucc).Carrier)
            (U : Set ((Kh n).stage j.castSucc).Carrier) (a t ρU : ℝ),
            (Tn n : ℝ) - (1 : ℝ) ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
            (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
              (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
              ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
                riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
                  ENNReal.ofReal ρU) →
            (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
              (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
              ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
                riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                    ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                      ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
                  ENNReal.ofReal ((A + 3) * 1)) →
            ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
              (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
              ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
              ∀ b : ℝ, 0 < b → b ≤ (1 / 200 : ℝ) → (Kh n).isParabolicallyRmControlledBall τ zz b →
                ENNReal.ofReal κU * ENNReal.ofReal b ^ 3 ≤
                  riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
                    ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                    (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)) ∧
          (∀ᶠ n in atTop, ∀ (c : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier)
            (U : Set ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier) (a t ρU : ℝ),
            (Tn n : ℝ) - (1 : ℝ) ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
            (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
              (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
              ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
                riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
                  ENNReal.ofReal ρU) →
            (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
              (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
              ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
                riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                    ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                      ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
                  ENNReal.ofReal ((A + 3) * 1)) →
            ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
              (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
              ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
              ∀ b : ℝ, 0 < b → b ≤ (1 / 200 : ℝ) → (Kh n).isParabolicallyRmControlledBall τ zz b →
                ENNReal.ofReal κU * ENNReal.ofReal b ^ 3 ≤
                  riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
                    ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                    (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)) ∧
          (∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
            ((K n).toHistory.event i).incoming.flow
            (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩
              Ici ((Tn n : ℝ) - (1 : ℝ) ^ (2 : ℕ) / 2)) phi) ∧
          ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ (j : ∀ k, Fin (K k).eventCount),
            (∀ k, (K k).time (j k).castSucc < (σ k : ℝ)) →
            (∀ k, (σ k : ℝ) < (K k).time (j k).succ) →
            ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop,
              ∀ (i : Fin (K n).eventCount)
                (_hi : (Tn n : ℝ) - (1 : ℝ) ^ (2 : ℕ) / 2 ≤ (K n).time i.succ)
                (b : ((K n).toHistory.event i).RetainedBoundaryIndex), i.succ ≤ (j n).castSucc →
                ((σ n : ℝ) - B / R n ≤ (K n).time i.succ ∨
                  (σ n : ℝ) - (K n).time i.succ ≤ θ₀ * ((((records (ind n) i).rescale (c n)
                    (hc n)).static b).neck.scale)⁻¹) →
                ((n : ℝ) + 1) * max ((n : ℝ) + 1)
                    ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ (2 : ℕ))⁻¹ ≤
                  (((records (ind n) i).rescale (c n) (hc n)).static b).neck.scale

theorem residual_of_tail_reduced_residual
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (hC2 : 0 ≤ C2) (h : TailShiftDriverResidualEstimate F q records ε C1 C2 Ctime T₀ Qt a₀) :
    driverResidualAtHorizon F q records ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨qK, T₀K, recK, hsep, hT₀K, hcanK, hacc, hrad, hord, r₀, w, hr₀, hw, hvol, Phi, hPhi,
    hPhiK, κU, phi, hκU, hphi, Q, a₀K, ha₀K, hHI, hδ, hscale, hbirth, hpinchK, hJ3, hT₀X,
    hrest⟩ :=
    h A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt
  have hslabT : ∀ n (i : Fin (K n).eventCount),
      ((K n).toHistory.event i).incoming.DerivativeBoundBefore Ctime (Q n)
        (min ((K n).time i.succ) (Tn n : ℝ)) := fun n i =>
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.DerivativeBoundBefore.mono _
      (hrest.1 n i (Fin.castSucc_lt_last i)) le_rfl le_rfl (min_le_left _ _)
  have hfinK : ∀ n, riemannianEDistOf ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (σ n)) (σ n))
      ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
        ((K n).toHistory.activeStage_mono (has n)) ((K n).toHistory.activeStage_mono (hsT n)))
      (y n) ≠ ⊤ := fun n => ne_top_of_lt (hball n)
  have hhalf := EventData.ObservedHistory.hhalf_of_room_one σ Tn R L hRpos hroom
  obtain ⟨Cst, hsurv, hext⟩ := j10Blk_of_tail
    (K := K) (σ := σ) (yK := y) (R := R) (Ctime := Ctime)
    (Cg := 4) (ε := ε) (C1 := C1) (C2 := C2) hC2
    (qK := qK) (T₀K := T₀K) (recordsK := recK) hcanK hacc hrad hord hT₀K
    (pF := fun n => q.rescale (c n) (hc n))
    (fun n i => (records (ind n) i).rescale (c n) (hc n)) hδ (phi := phi) hphi
    (Q := Q) (a₀K := a₀K) hHI hscale hbirth hpinchK
    Tn aSeed haT hsT has pT seedTrace hslabT hclock h1 hsm hhalf (L := L) hL
    hgood hRdef hRpos hRr hfinK hsep hev (DifferentialGeometry.Analysis.Estimates.div_pos_of_eq_div ha₀ hc ha₀K) hT₀X hJ3
  exact ⟨qK, T₀K, recK, hsep, hT₀K, hcanK, hacc, hrad, hord, Cst, hsurv, hext, r₀, w, hr₀, hw,
    hvol, Phi, hPhi, hPhiK, κU, phi, hκU, hphi, Q, a₀K, hHI, hδ, hscale, hbirth, hpinchK, hrest⟩

end DifferentialGeometry.RicciFlow.LongTime
