import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DrvJ10SlotsDJ
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DextDriverDrvW

/-!
# DRV-J10F G3：DrvResE 孪生——`hsurvive` / `hextend` 槽换成 J10 帧 producer 前提包（`_DJ`）

* `J10ResE_DJ`（逐字缩写 def，非合同 Prop；R29 同类）：CXJP binder 块（J10CORE / J10GEN `hceilQ` /
  CXJP 三 producer 共用的 B5 核族 + J10WIRE (B) 族 + `hsepX` / `hfinX`）在 prefix 帧
  `H n := (K n).prefixAt (j n).castSucc`、`G n := (K n).event (j n)` incoming 上的 ∃ 链；
* `DrvResE_DJ`：DRVWIRE `DrvResE_DW` 逐字，唯一改动：`∃ Cst, hsurvive ∧ hextend ∧ …` 两槽合取 ⇒
  `J10ResE_DJ K σ y R ∧ …`（其余合取、F-24-8 同元组 records 包 `qK/T₀K/recordsK`、`Q`、`a₀K`、`phi` 不动）；
* `drvResE_DW_of_DJ`（PROVED）：`DrvResE_DJ → DrvResE_DW`。桥内付：事件指标 `j`（前缀 `∃ j`，choose）、
  `yG` / `ys`（`cast`，stage 识别 `activeStage_eq_of_mem_slab_DJ` / `eventPrefix_activeStage_val`）、
  `hend hGi hat hts`（prefixAt / event_initial / 前缀 hjt htj）、`hHs hts'`（rfl）、`hRn`
  （`R = scalar(σ, y)` ⇐ `scalar_eq_of_eventPrefix_P6JGH` + `scal_of_extendAt_P6D2`）、`hR`、`hRlim`
  （前缀 `0 < R`、`k + 1 ≤ R`）；两槽由 G2 `drvSlots_K_of_J10_DJ` 给出；
* `hDrvJ_of_drvRes_DJ` / `hDext_of_drvRes_DJ`：DRVWIRE 桥孪生（陈述逐字，仅 `hres` 类型换 `DrvResE_DJ`）。
无新顶层 binder；不假设 `hqR`。生成器 `build-logs/scratch/DRVJ10F/gen/g3.py`。
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

open ObservedHistory (DepthExtendable)

/-- slab 内部时刻的 `activeStage`（`_DJ`；`activeStage_eq_of_mem_slab_P6JG3H` 同证）。 -/
theorem activeStage_eq_of_mem_slab_DJ (K : RetainedCoreHistory.{u})
    (j : Fin K.eventCount) (τ : Icc (0 : ℝ) K.toHistory.horizon)
    (h1 : K.time j.castSucc ≤ τ) (h2 : (τ : ℝ) < K.time j.succ) :
    K.toHistory.activeStage τ = j.castSucc :=
  (K.toHistory.mem_stageDomain_iff τ j.castSucc).mp (by
    simpa only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] using
      (show (τ : ℝ) ∈ Ico (K.time j.castSucc) (K.time j.succ) from ⟨h1, h2⟩))

/-- **J10 帧 producer 前提包（`_DJ`，逐字缩写 def，非合同 Prop）**：对每个事件指标选取
`j`（`time (j n).castSucc < σ n < time (j n).succ`），prefix 帧 `H n := (K n).prefixAt (j n).castSucc`、
`G n := (K n).event (j n)` 的 incoming slab、`s := time (j n).succ`、`t := σ`（`Hs`/`ts` 即
`(K n).eventPrefix (j n) (σ n)` 的 extendAt 形，定义等）上，CXJP `crossingDepthHI_extend_noJ10_CXJP` 的
binder 块（`P6J10DepthExtendCXJP.lean:47–136`）去掉在桥内付清的
`s t H G y hend hGi hat hts Hs ts ys R hHs hts' hys hRn hR hRlim` 后，按原顺序写成 ∃ 链。 -/
def J10ResE_DJ (K : ℕ → RetainedCoreHistory.{u}) (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier) (R : ℕ → ℝ) : Prop :=
  ∀ (j : ∀ n, Fin (K n).eventCount) (hjt : ∀ n, (K n).time (j n).castSucc < (σ n : ℝ))
    (htj : ∀ n, (σ n : ℝ) < (K n).time (j n).succ)
    (yG : ∀ n, ((K n).stage (j n).castSucc).Carrier), (∀ n, HEq (yK n) (yG n)) →
  let H : ℕ → RetainedCoreHistory.{u} := fun n => (K n).prefixAt (j n).castSucc
  let s : ℕ → ℝ := fun n => (K n).time (j n).succ
  let t : ℕ → ℝ := fun n => (σ n : ℝ)
  let G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n) :=
    fun n => ((K n).toHistory.event (j n)).incoming
  let y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier := yG
  let hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon :=
    fun n => (K n).prefixAt_time_last _
  let hGi : ∀ n, (G n).flow.base.metric ((H n).time (Fin.last (H n).eventCount)) =
        (H n).initialMetric (Fin.last (H n).eventCount) := fun n => (K n).event_initial (j n)
  let hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n := hjt
  let hts : ∀ n, t n < s n := htj
  let Hs : ℕ → ObservedHistory.{u} := fun n =>
    ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory
  let ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon := fun n =>
    (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)
  ∀ (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier), (∀ n, HEq (ys n) (y n)) →
    ∃ (Ctime : ℝ≥0),
    ∃ (phi : ℝ → ℝ),
    ∃ (_ : Perelman.AdmissiblePinchingFunction phi),
    ∃ (D : ℕ → ℝ),
    ∃ (θcap : ℕ → ℝ),
    ∃ (qcan : ℕ → ℝ),
    ∃ (T₀ : ℕ → ℝ),
    ∃ (p : ℕ → CutoffParameters),
    ∃ (pF : ℕ → CutoffParameters),
    ∃ (δb : ℕ → ℝ),
    ∃ (records : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
        GeometricCutoffRecord (H n).toHistory i (p n)),
    ∃ (_ : ∀ n i, GeometricCutoffRecord (H n).toHistory i (pF n)),
    ∃ (a₀ : ℕ → ℝ),
    ∃ (_ : ∀ n x, InFixedHamiltonIveyRegion ((H n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((H n).initialMetric 0) x),
    ∃ (_ : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow),
    ∃ (_ : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
        (pF n).delta ((H n).time i.succ) ≤ δb n),
    ∃ (_ : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n),
    ∃ (_ : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
        D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1)),
    ∃ (_ : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale),
    ∃ (_ : ∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n * ((records n i hi).static b).neck.scale),
    ∃ (_ : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n),
    ∃ (_ : ∀ n, (∀ j : Fin (H n).eventCount, Perelman.PhiAlmostNonnegative
          ((H n).toHistory.event j).incoming.flow
          (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (T₀ n)) phi) ∧
        Perelman.PhiAlmostNonnegative (G n).flow
          (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩ Ici (T₀ n)) phi),
    ∃ (_ : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount)),
    ∃ (_ : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n)),
    ∃ (_ : ∀ n, ¬ ∃ (j : Fin (H n).eventCount) (hj : T₀ n ≤ (H n).time j.succ)
        (hl : j.succ ≤ Fin.last (H n).eventCount)
        (A : BackwardPointTrace (H n).toHistory j.succ (Fin.last (H n).eventCount) hl (y n))
        (b : ((H n).toHistory.event j).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point j.succ le_rfl hl = ((records n j hj).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
          t n - (H n).time j.succ ≤ θcap n * (((records n j hj).static b).neck.scale)⁻¹),
    ∃ (_ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (y n)),
    ∃ (_ : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop),
    ∃ (eps : ℝ),
    ∃ (C1' : ℝ),
    ∃ (C2' : ℝ),
    ∃ (Cg : ℝ),
    ∃ (Ctime' : ℝ≥0),
    ∃ (Tn : ∀ n, Icc (0 : ℝ) (Hs n).horizon),
    ∃ (aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon),
    ∃ (haT : ∀ n, aSeed n ≤ Tn n),
    ∃ (hsT : ∀ n, ts n ≤ Tn n),
    ∃ (has : ∀ n, aSeed n ≤ ts n),
    ∃ (pT : ∀ n, ((Hs n).stageAt (Tn n)).Carrier),
    ∃ (seedTrace : ∀ n, BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
        ((Hs n).activeStage (Tn n)) ((Hs n).activeStage_mono (haT n)) (pT n)),
    ∃ (L : ℕ → ℝ),
    ∃ (_ : Tendsto L atTop atTop),
    ∃ (_ : ∀ n, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ ts n),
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
          (Hs n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z),
    ∃ (_ : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ ts n - T / R n),
    ∃ (r : ℝ),
    ∃ (_ : 0 ≤ C2'),
    ∃ (_ : 0 < r),
    ∃ (_ : ∀ n, GC.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (pT n) r),
    ∃ (_ : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2),
    ∃ (a₀X : ℕ → ℝ),
    ∃ (_ : ∀ n, 0 ≤ a₀X n),
    ∃ (_ : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
        InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀X n + τ) x),
    ∃ (_ : ∀ n, 1 ≤ R n * aSeed n),
    ∃ (qX : ℕ → CutoffParameters),
    ∃ (T₀X : ℕ → ℝ),
    ∃ (_ : ∀ n, T₀X n ≤ aSeed n),
    ∃ (recordsX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
        GeometricCutoffRecord (Hs n) e (qX n)),
    ∃ (_ : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
        ((Hs n).event e).old = ((Hs n).event e).transition.trace.retainedCore),
    ∃ (_ : ∀ n (e : Fin (Hs n).eventCount) (he : T₀X n ≤ (Hs n).time e.succ) b,
        ((recordsX n e he).static b).hasCanonicalWindow),
    ∃ (_ : ∀ n, StandardCap.transitionEnd + 10 < (qX n).modelRadius),
    ∃ (_ : ∀ n : ℕ, (qX n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)),
    ∃ (_ : ∀ n, 2 ≤ (qX n).modelOrder),
    ∃ (_ : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ (e : Fin (Hs n).eventCount)
        (he : T₀X n ≤ (Hs n).time e.succ) b, (aSeed n : ℝ) < (Hs n).time e.succ →
          M * R n < ((recordsX n e he).static b).neck.scale),
    ∃ (_ : ∀ n, riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
          ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
            ((Hs n).activeStage_mono (hsT n))) (ys n) ≠ ⊤),
    True

/-- **driver 剩余前提核孪生（`_DJ`）**：`DrvResE_DW` 逐字，`hsurvive` / `hextend` 两槽 ⇒
`J10ResE_DJ K σ y R`。逐字缩写，非合同 Prop。 -/
def DrvResE_DJ {P : OrientedThreeStage.{u}} {g : P.Metric} (F : GC.Interface.RawSurgery P g)
    (q : CutoffParameters) (records : GC.LongTime.Ch11.CutoffRecords_C11S F q) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, GC.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → RetainedCoreHistory.{u} := fun k => (Ho k).rescale_P6N (c k) (hc k)
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime_P6X (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale_P6X (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, GC.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
          (∀ k, R k ≤ ((q.rescale_P6N (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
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
        ∃ (qK : ℕ → CutoffParameters) (T₀K : ℕ → ℝ)
          (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
            GeometricCutoffRecord (K n).toHistory i (qK n)),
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
          J10ResE_DJ K σ y R ∧
          ∃ (r₀ w : ℝ), 0 < r₀ ∧ 0 < w ∧
          (∀ᶠ n in atTop,
              ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
                Integral.Measure.riemannianVolumeMeasure ThreeModel ((Kh n).stageAt (σ n)).Carrier
                  ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                  (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
                    (r₀ / Real.sqrt (R n)))) ∧
          ∃ (Phi : ℝ → ℝ), Perelman.AdmissiblePinchingFunction Phi ∧
          (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
              ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
                  (D / Real.sqrt (R n)),
              ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
              ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
                ((Kh n).activeStage_mono hvt) x,
                curvatureOperatorLowerBoundAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
                  (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt))
                  (metricAlgebraicCurvatureTensorAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
                    (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)))
                  (Phi (metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
                    (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt))))) ∧
          ∃ (κU : ℝ) (phi : ℝ → ℝ), 0 < κU ∧ Perelman.AdmissiblePinchingFunction phi ∧
          ∃ (Q a₀K : ℕ → ℝ),
          (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀K n) x ∧
            -3 / a₀K n ≤ metricScalarAt ((K n).initialMetric 0) x) ∧
          (∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
            (q.rescale_P6N (c n) (hc n)).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) ∧
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
            ((recordsK n i hi).static b).neck.scale) ∧
          (∀ᶠ n in atTop, ∀ i hi b,
            1 ≤ a₀K n * ((recordsK n i hi).static b).neck.scale) ∧
          (∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
            ((K n).toHistory.event i).incoming.flow
            (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀K n)) phi) ∧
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
                  riemannianVolumeMeasure ThreeModel ((Kh n).stageAt τ).Carrier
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
                  riemannianVolumeMeasure ThreeModel ((Kh n).stageAt τ).Carrier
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
                  (σ n : ℝ) - (K n).time i.succ ≤ θ₀ * ((((records (ind n) i).rescale_P6M (c n)
                    (hc n)).static b).neck.scale)⁻¹) →
                ((n : ℝ) + 1) * max ((n : ℝ) + 1)
                    ((q.rescale_P6N (c n) (hc n)).neckRadius (Tn n) ^ (2 : ℕ))⁻¹ ≤
                  (((records (ind n) i).rescale_P6M (c n) (hc n)).static b).neck.scale

/-- **`DrvResE_DJ → DrvResE_DW`（`_DJ`，PROVED）**：见文件头。 -/
theorem drvResE_DW_of_DJ {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {q : CutoffParameters}
    {records : GC.LongTime.Ch11.CutoffRecords_C11S F q} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} (h : DrvResE_DJ F q records ε C1 C2 Ctime T₀ Qt) :
    DrvResE_DW F q records ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  refine Exists.elim
    (h A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt) ?_
  intro qK hh₁
  refine Exists.elim hh₁ ?_
  intro T₀K hh₂
  refine Exists.elim hh₂ ?_
  intro recK hh₃
  refine And.elim ?_ hh₃
  intro hsep hh₄
  refine And.elim ?_ hh₄
  intro hT₀K hh₅
  refine And.elim ?_ hh₅
  intro hcanK hh₆
  refine And.elim ?_ hh₆
  intro hacc hh₇
  refine And.elim ?_ hh₇
  intro hrad hh₈
  refine And.elim ?_ hh₈
  intro hord hh₉
  refine And.elim ?_ hh₉
  intro hJ hrest
  choose j hjt htj using hev
  have hact : ∀ n, (K n).toHistory.activeStage (σ n) = (j n).castSucc := fun n =>
    activeStage_eq_of_mem_slab_DJ (K n) (j n) (σ n) (hjt n).le (htj n)
  let yG : ∀ n, ((K n).stage (j n).castSucc).Carrier := fun n =>
    cast (congrArg (fun m => ((K n).stage m).Carrier) (hact n)) (y n)
  have hyG : ∀ n, HEq (y n) (yG n) := fun n => (cast_heq _ _).symm
  let Hs : ℕ → ObservedHistory.{u} := fun n =>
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
  have hJpack := hJ j hjt htj yG hyG ys hys
  refine Exists.elim hJpack ?_
  clear hJpack
  intro Ctime_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro phi_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hphi_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro D_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro θcap_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro qcan_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro T₀_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro p_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro pF_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro δb_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro records_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro recordsF_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro a₀_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hHI_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hcan_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hδF_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hqcan_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hpar_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hscale_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hbirthA_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hθcap_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hpinch_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hslab_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hderG_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hnot_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hT₀_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hRt_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro eps_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro C1'_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro C2'_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro Cg_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro Ctime'_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro Tn_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro aSeed_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro haT_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hsT_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro has_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro pT_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro seedTrace_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro L_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hL_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hgood_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hwin_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro r_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hC2_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hr_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hsmall_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hclock_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro a₀X_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro ha₀X_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hpinX_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hRa_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro qX_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro T₀X_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hT₀X_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro recordsX_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hOldX_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hcanX_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hDmX_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro haccX_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hmX_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hsepX_e hJpack
  refine Exists.elim hJpack ?_
  clear hJpack
  intro hfinX_e hJpack
  clear hJpack
  have hscalE := ObservedHistory.scal_of_extendAt_P6D2
    (H := fun n => (K n).prefixAt (j n).castSucc)
    (G := fun n => ((K n).toHistory.event (j n)).incoming) (s := fun n => (K n).time (j n).succ)
    (y := yG) (fun n => (K n).prefixAt_time_last _) (fun n => (K n).event_initial (j n)) hjt htj
    Hs ts ys (fun n => ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n)) rfl
    HEq.rfl hys (fun _ => rfl)
  have hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n) (yG n) :=
    fun n => (hRdef n).trans ((ObservedHistory.scalar_eq_of_eventPrefix_P6JGH (K n) (j n) (hjt n)
      (htj n) (ts n) (σ n) (hσ' n) (ys n) (y n) (hysK n)).symm.trans (hscalE n))
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_mono hRr (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  refine Exists.elim (ObservedHistory.drvSlots_K_of_J10_DJ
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
    (qX := qX_e) (T₀X := T₀X_e) (hT₀X := hT₀X_e) (recordsX := recordsX_e) (hOldX := hOldX_e)
    (hcanX := hcanX_e) (hDmX := hDmX_e) (haccX := haccX_e) (hmX := hmX_e) (hsepX := hsepX_e)
    (hfinX := hfinX_e)
    (fun n => (K n).prefixAt_time_last _) (fun n => (K n).event_initial (j n)) hjt htj
    Hs ts ys R rfl HEq.rfl hys hRn hRpos hRlim
    K j (fun n => (σ n : ℝ)) hjt htj hHs' σ y hσ' hysK) ?_
  intro Cst hSE
  refine And.elim ?_ hSE
  intro hsurv hext
  exact ⟨qK, T₀K, recK, hsep, hT₀K, hcanK, hacc, hrad, hord, Cst, hsurv, hext, hrest⟩

/-- **hDrvJ 桥孪生（`_DJ`）**：`hDrvJ_of_drvRes_DW` 陈述逐字，`hres : DrvResE_DJ`。 -/
theorem hDrvJ_of_drvRes_DJ {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T₀ Qt : ℕ → ℝ}
    (hε : 0 < ε) (hεX : ε ≤ crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ crossingNeckAccuracy.{u})
    (hεle : ε ≤ coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : GC.LongTime.Ch11.TimeDerivativeSupply_C11E F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      KappaSeedWindowFwd_C11PK (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : GC.LongTime.Ch11.CutoffRecords_C11S F q)
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (hres : DrvResE_DJ F q records ε C1 C2 Ctime T₀ Qt) :
    ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, GC.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → RetainedCoreHistory.{u} := fun k => (Ho k).rescale_P6N (c k) (hc k)
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime_P6X (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale_P6X (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, GC.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
          (∀ k, R k ≤ ((q.rescale_P6N (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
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
        ∃ (qK : ℕ → CutoffParameters) (T₀K : ℕ → ℝ)
          (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
            GeometricCutoffRecord (K n).toHistory i (qK n)),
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
          ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
            ∀ T : ℝ, 0 < T → ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T :=
  @hDrvJ_of_drvRes_DW P g F q ε C1 C2 Ctime T₀ Qt
    hε hεX hεN hεle hC2 hanti hder hfresh records hfine
    (@drvResE_DW_of_DJ P g F q records ε C1 C2 Ctime T₀ Qt hres)

/-- **hDext 桥孪生（`_DJ`）**：`hDext_of_drvRes_DW` 陈述逐字，`hres : DrvResE_DJ`。 -/
theorem hDext_of_drvRes_DJ {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T₀ Qt : ℕ → ℝ}
    (hε : 0 < ε) (hεX : ε ≤ crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ crossingNeckAccuracy.{u})
    (hεle : ε ≤ coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : GC.LongTime.Ch11.TimeDerivativeSupply_C11E F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      KappaSeedWindowFwd_C11PK (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : GC.LongTime.Ch11.CutoffRecords_C11S F q)
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (hres : DrvResE_DJ F q records ε C1 C2 Ctime T₀ Qt) :
    ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, GC.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → RetainedCoreHistory.{u} := fun k => (Ho k).rescale_P6N (c k) (hc k)
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime_P6X (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale_P6X (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, GC.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
          (∀ k, R k ≤ ((q.rescale_P6N (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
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
        (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
            ∀ T : ℝ, 0 < T → DepthExtendable Kh σ y R (φ ∘ ψ) T) :=
  @hDext_of_drvRes_DW P g F q ε C1 C2 Ctime T₀ Qt
    hε hεX hεN hεle hC2 hanti hder hfresh records hfine
    (@drvResE_DW_of_DJ P g F q records ε C1 C2 Ctime T₀ Qt hres)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
