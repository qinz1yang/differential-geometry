import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6GapProdFinalJ6W
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DrvResEngineSupplyT0K

/-!
# FSUP G4：final producer 的元组档孪生（`_FS`；路线 A：conj2 前提档同改为 `thetaF_FS` 的元组档）

`P6GapProdFinalJ6W`（sha256 `c91a052c18370fbc`）的文本孪生，只动两处：
(i) `∀ p recordsK` 块（conj2）的前提档由固定 1/(n+1) 档（`ζ = δ₀ = 1/(n+1)`、`Rn = n+1`、`m₀ = n+2`）换成
调用方给定的元组档 `(ζ, Rn, δ₀, m₀)`，J7b 因子 `n+1` 换成 `max (n+1) (Nf n)`
（`HgwResJFOpen_FS` / `HgwResJF8Open_FS`，逐字缩写 def，非合同 Prop）；
(ii) `diagonalPack_nom_CXKN`（本就对 `(Cb Rn ζ δ₀ m₀)` 参数化）按元组档调用，所得 `δ ≤ δ₀`、精度 `≤ ζ`、
半径 `≥ Rn`、阶 `≥ m₀` 经 `ζ ≤ 1/(n+1)` 等降为固定档喂给 `hJ11F / hJ15F / hdistC`（它们的前提档不变）；
J6 由 `j6N_of_recent_aSeed_FS`
（`birthN_aSeed_T0K` 的 hwit 版，因子 `max (n+1) (Nf n)`）给出，`n+1` 因子的 J6 由单调性推出。
**不改** tracked 的 `diagonalPack_nom_CXKN`（J 侧 consumer 在用）。
生成器 `build-logs/scratch/O-CH11-FSUP/gen/g8_gp.py`。
-/

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

open Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)
open GC.LongTime.Ch11 (p6CoarseC_C11GT6 p6CoarseC_eq_C11GT6 p6FineEta_C11GT6 p6FineEta_pos_C11GT6
  p6FineEta_le_C11GT6)

namespace ObservedHistory

open GC.LongTime.Ch11 (p6CoarseCH2_CH2 one_le_p6CoarseCH2_CH2 p6CoarseC_le_p6CoarseCH2_CH2)

/-- KNOM 阈值（元组档）：`diagonalPack_nom_CXKN` 取档 `(Cb = 1/(n+1)², Rn, ζ, δ₀, m₀, Q := 0)` 的 `Tmin`。 -/
def lateThrJF_FS {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {q : CutoffParameters}
    (records : GC.LongTime.Ch11.CutoffRecords_C11S F q)
    (hP5L : ∀ (D ε : ℝ) (m : ℕ), 0 < ε → ∃ T : ℝ, ∀ k, ∃ p : CutoffParameters,
      p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧ p.fixed = q.fixed ∧
      p.recenterConstant = q.recenterConstant ∧ D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ε ∧
      m ≤ p.modelOrder ∧ ∃ rs : ∀ i : Fin (F.tower.history k).eventCount,
        T ≤ (F.tower.history k).time i.succ →
        GeometricCutoffRecord (F.tower.history k).toHistory i p,
      (∀ i hi b, GC.LongTime.Ch11.linkedCanonicalWindow_C11E ((rs i hi).static b)) ∧
      ∀ i hi, (rs i hi).nominalRadius = (records k i).nominalRadius ∧
        (rs i hi).delta = (records k i).delta ∧
        (rs i hi).order = (records k i).order ∧
        (∀ α, HEq ((rs i hi).neck α) ((records k i).neck α)) ∧
        (∀ b, ((rs i hi).static b).neck.scale = ((records k i).static b).neck.scale) ∧
        ∀ (b) (z : ThreeBall),
          ((rs i hi).static b).inclusion (((rs i hi).static b).witness.cap z) =
            ((records k i).static b).inclusion (((records k i).static b).witness.cap z))
    (hδq : Tendsto q.delta atTop (𝓝 0)) (hanti : AntitoneOn q.neckRadius (Ici 0)) {a₀ : ℝ}
    (ha₀ : 0 < a₀) (Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ) (hζ : ∀ n, 0 < ζ n) (hδ₀ : ∀ n, 0 < δ₀ n) :
    ℕ → ℝ :=
  Classical.choose (diagonalPack_nom_CXKN (H := F.tower.history) records
    (fun n => 1 / ((n : ℝ) + 1) ^ 2) Rn ζ δ₀ m₀ (fun n => ⟨by positivity, le_rfl⟩) hζ hδ₀ ha₀
    (fun _ => 0) hP5L hδq hanti)

/-- **J6（元组因子，`_FS`，PROVED）**：实际 `records` 上 hwit + recent（因子 `max (n+1) (Nf n)`，
`birthN_aSeed_T0K`）+ cutoff `K₀ = c·aSeed` ⇒ J6' `max (n+1) (Nf n)·max((n+1)/c, Qs) ≤ scale`。 -/
theorem j6N_of_recent_aSeed_FS {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {q : CutoffParameters}
    (records : GC.LongTime.Ch11.CutoffRecords_C11S F q)
    (hrcs : GC.LongTime.Ch11.RecentCutoffSupply_C11S records)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (hδq : Tendsto q.delta atTop (𝓝 0))
    (ind : ℕ → ℕ) (Nf : ℕ → ℝ) {T₀ c aS Tn Tno R : ℕ → ℝ}
    (hTr : ∀ n, recentThrN_HNS hrcs Nf n ≤ T₀ n)
    (hT₀Λ : ∀ n, lateLambdaThr_P6HA q hδq ≤ T₀ n) (hT0k : ∀ n, T₀ n ≤ c n * aS n)
    (hc : ∀ n, 0 < c n) (hTno : ∀ n, Tno n = c n * Tn n) (hTno0 : ∀ n, 0 ≤ Tno n)
    (h2c : ∀ n, 2 * c n < Tno n) (haS : ∀ n, aS n = Tn n - 1 ^ 2)
    (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) (hRρ' : ∀ n, R n ≤ c n * (q.neckRadius (Tno n) ^ 2)⁻¹)
    {p : ℕ → CutoffParameters}
    (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
      c n * aS n ≤ (F.tower.history (ind n)).time i.succ →
        GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n))
    (hsc : ∀ n i hi b, ((recordsK n i hi).static b).neck.scale =
      ((records (ind n) i).static b).neck.scale) :
    ∀ (n : ℕ) i hi b, max ((n : ℝ) + 1) (Nf n) * max (((n : ℝ) + 1) / c n)
      (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) ≤
      ((recordsK n i hi).static b).neck.scale := by
  intro n i hi b
  rw [hsc n i hi b, ← max_assoc, max_self]
  have hN : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hcn := hc n
  have hρc : ((n : ℝ) + 1) / c n ≤ (q.neckRadius (Tno n) ^ 2)⁻¹ := by
    rw [div_le_iff₀ hcn, mul_comm]
    exact (hRr n).trans (hRρ' n)
  rw [max_eq_right hρc]
  exact birthN_aSeed_T0K records hrcs hanti hδq ind Nf hTr hT₀Λ hT0k hc hTno hTno0 h2c haS n i hi b

/-- 缩档后的 conj2（含 conj1 的 `DepthExtendable` 合取），逐字缩写 def（非合同 Prop）：GP final producer 的
`hOpenFJ{8}` 型，唯一改动——`∀ p recordsK` 块前提档由固定 1/(n+1) 档换成元组档
`(ζ n, Rn n, m₀ n, δ₀ n)`，J7b 因子 `n+1` 换成 `max (n+1) (Nf n)`。 -/
def HgwResJFOpen_FS {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (q : CutoffParameters)
    (records : GC.LongTime.Ch11.CutoffRecords_C11S F q) (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (a₀ : ℝ)
    (T₀ Qt : ℕ → ℝ) (Nf ζ Rn δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ) : Prop :=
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
          (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
            (σ k : ℝ) < (Kh k).horizon) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → CutoffParameters)
          (recordsK : ∀ n (i : Fin (Ho n).eventCount),
            c n * (aSeed n : ℝ) ≤ (Ho n).time i.succ →
            GeometricCutoffRecord (Ho n).toHistory i (p n)),
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            q.delta ((Ho n).time i.succ) ≤ δ₀ n) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ ζ n) →
          (∀ n : ℕ, Rn n ≤ (p n).modelRadius) →
          (∀ n : ℕ, m₀ n ≤ (p n).modelOrder) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((recordsK n i hi).static b).neck.scale =
            ((records (ind n) i).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, max ((n : ℝ) + 1) (Nf n) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) (yG' : ((K n).stage (Fin.last (K n).eventCount)).Carrier),
        HEq (y n) yG' →
        ¬ (∃ (i : Fin (K n).eventCount)
        (hi : max 1 (c n * (aSeed n : ℝ) / c n) ≤ (K n).time i.succ)
        (hl : i.succ ≤ Fin.last (K n).eventCount)
        (A : BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl yG')
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl =
          (((Ho n).recordsKRescale_P6X3 (hc n) (recordsK n) i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          (σ n : ℝ) - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) *
              ((((Ho n).recordsKRescale_P6X3 (hc n) (recordsK n) i hi).static b).neck.scale)⁻¹))) ∧
          (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
            ∀ T : ℝ, 0 < T → ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T)

/-- 缩档后的 conj2（含 conj1 的 `DepthExtendable` 合取），逐字缩写 def（非合同 Prop）：GP final producer 的
`hOpenFJ{8}` 型，唯一改动——`∀ p recordsK` 块前提档由固定 1/(n+1) 档换成元组档
`(ζ n, Rn n, m₀ n, δ₀ n)`，J7b 因子 `n+1` 换成 `max (n+1) (Nf n)`。 -/
def HgwResJF8Open_FS {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : GC.Interface.RawSurgery P g) (q : CutoffParameters)
    (records : GC.LongTime.Ch11.CutoffRecords_C11S F q) (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (a₀ : ℝ)
    (T₀ Qt : ℕ → ℝ) (Nf ζ Rn δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ) : Prop :=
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
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl (p6FineEta_C11GT6 ε)
            (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε))
            (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε))
            (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε)).toNNReal (σ k) (y k)) →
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
              8 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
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
          (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
            (σ k : ℝ) < (Kh k).horizon) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → CutoffParameters)
          (recordsK : ∀ n (i : Fin (Ho n).eventCount),
            c n * (aSeed n : ℝ) ≤ (Ho n).time i.succ →
            GeometricCutoffRecord (Ho n).toHistory i (p n)),
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            q.delta ((Ho n).time i.succ) ≤ δ₀ n) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ ζ n) →
          (∀ n : ℕ, Rn n ≤ (p n).modelRadius) →
          (∀ n : ℕ, m₀ n ≤ (p n).modelOrder) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((recordsK n i hi).static b).neck.scale =
            ((records (ind n) i).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, max ((n : ℝ) + 1) (Nf n) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) (yG' : ((K n).stage (Fin.last (K n).eventCount)).Carrier),
        HEq (y n) yG' →
        ¬ (∃ (i : Fin (K n).eventCount)
        (hi : max 1 (c n * (aSeed n : ℝ) / c n) ≤ (K n).time i.succ)
        (hl : i.succ ≤ Fin.last (K n).eventCount)
        (A : BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl yG')
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl =
          (((Ho n).recordsKRescale_P6X3 (hc n) (recordsK n) i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          (σ n : ℝ) - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) *
              ((((Ho n).recordsKRescale_P6X3 (hc n) (recordsK n) i hi).static b).neck.scale)⁻¹))) ∧
          (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
            ∀ T : ℝ, 0 < T → ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T)

/-- final producer（元组档，`_FS`）：见文件头。 -/
theorem hgapJF_locCR_of_producers_J16_FS {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (records : GC.LongTime.Ch11.CutoffRecords_C11S F q)
    (hP5L : ∀ (D ε : ℝ) (m : ℕ), 0 < ε → ∃ T : ℝ, ∀ k, ∃ p : CutoffParameters,
      p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧ p.fixed = q.fixed ∧
      p.recenterConstant = q.recenterConstant ∧ D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ε ∧
      m ≤ p.modelOrder ∧ ∃ rs : ∀ i : Fin (F.tower.history k).eventCount,
        T ≤ (F.tower.history k).time i.succ →
        GeometricCutoffRecord (F.tower.history k).toHistory i p,
      (∀ i hi b, GC.LongTime.Ch11.linkedCanonicalWindow_C11E ((rs i hi).static b)) ∧
      ∀ i hi, (rs i hi).nominalRadius = (records k i).nominalRadius ∧
        (rs i hi).delta = (records k i).delta ∧
        (rs i hi).order = (records k i).order ∧
        (∀ α, HEq ((rs i hi).neck α) ((records k i).neck α)) ∧
        (∀ b, ((rs i hi).static b).neck.scale = ((records k i).static b).neck.scale) ∧
        ∀ (b) (z : ThreeBall),
          ((rs i hi).static b).inclusion (((rs i hi).static b).witness.cap z) =
            ((records k i).static b).inclusion (((records k i).static b).witness.cap z))
    {Ctime₀ : ℝ≥0} (hTD : GC.LongTime.Ch11.TimeDerivativeSupply_C11E F q.neckRadius Ctime₀)
    (hCt0 : Ctime₀ ≤ Ctime)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (Nf ζ Rn δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ) (hζ : ∀ n, 0 < ζ n)
    (hζle : ∀ n, ζ n ≤ 1 / ((n : ℝ) + 1)) (hRn : ∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n)
    (hδ₀ : ∀ n, 0 < δ₀ n) (hδ₀le : ∀ n, δ₀ n ≤ 1 / ((n : ℝ) + 1))
    (hm₀ : ∀ n : ℕ, n + 2 ≤ m₀ n)
    {T₀ Qt : ℕ → ℝ}
    (hT₀ : ∀ n, lateThrJF_FS records hP5L hδq hanti ha₀ Rn ζ δ₀ m₀ hζ hδ₀ n ≤ T₀ n)
    (hrcs : GC.LongTime.Ch11.RecentCutoffSupply_C11S records)
    (hTrN : ∀ n, recentThrN_HNS hrcs Nf n ≤ T₀ n)
    (hT₀Λ : ∀ n, lateLambdaThr_P6HA q hδq ≤ T₀ n)
    (hJ11F : ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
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
          ∀ (hT₀l : ∀ k, T₀ k ≤ c k * (aSeed k : ℝ)),
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          ∀ (hRpos : ∀ k, 0 < R k), (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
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
          (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
            (σ k : ℝ) < (Kh k).horizon) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → CutoffParameters)
          (recordsK0 : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            GeometricCutoffRecord (Ho n).toHistory i (p n)),
          let recordsK : ∀ n (i : Fin (Ho n).eventCount),
              c n * (aSeed n : ℝ) ≤ (Ho n).time i.succ →
              GeometricCutoffRecord (Ho n).toHistory i (p n) :=
            fun n i hi => recordsK0 n i ((hT₀l n).trans hi)
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            q.delta ((Ho n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) →
          (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((recordsK n i hi).static b).neck.scale =
            ((records (ind n) i).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∃ κd : ℝ, 0 < κd ∧ ∀ D Lv B : ℝ, 0 < D → 0 < Lv → 0 < B → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Ho n).toHistory.stageMetric
            ((Ho n).toHistory.activeStage ((Ho n).unscaleTime_P6X (hc n) (σ n)))
            ((Ho n).unscaleTime_P6X (hc n) (σ n)))
            ((Ho n).uncastRescale_P6CK (hc n) (σ n) (y n)) (D / Real.sqrt (R n / c n)),
        ∀ (v : Icc (0 : ℝ) (Ho n).toHistory.horizon)
          (hvt : v ≤ (Ho n).unscaleTime_P6X (hc n) (σ n)),
          (((Ho n).unscaleTime_P6X (hc n) (σ n) : Icc (0 : ℝ) (Ho n).toHistory.horizon) : ℝ) -
            B / (R n / c n) ≤ v →
        ∀ tr : BackwardPointTrace (Ho n).toHistory ((Ho n).toHistory.activeStage v)
          ((Ho n).toHistory.activeStage ((Ho n).unscaleTime_P6X (hc n) (σ n)))
          ((Ho n).toHistory.activeStage_mono hvt) x,
        ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ Lv →
          (Ho n).toHistory.isParabolicallyRmControlledBall v
            (tr.point ((Ho n).toHistory.activeStage v) le_rfl
              ((Ho n).toHistory.activeStage_mono hvt))
            (ϱ / Real.sqrt (R n / c n)) →
          ENNReal.ofReal (κd * ϱ ^ 3) ≤
            ballVolume (scaleMetric (R n / c n) (div_pos (hRpos n) (hc n))
              ((Ho n).toHistory.stageMetric ((Ho n).toHistory.activeStage v) v))
              (tr.point ((Ho n).toHistory.activeStage v) le_rfl
                ((Ho n).toHistory.activeStage_mono hvt)) ϱ)))
    (hJ15F : ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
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
          ∀ (hT₀l : ∀ k, T₀ k ≤ c k * (aSeed k : ℝ)),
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
          (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
            (σ k : ℝ) < (Kh k).horizon) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → CutoffParameters)
          (recordsK0 : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            GeometricCutoffRecord (Ho n).toHistory i (p n)),
          let recordsK : ∀ n (i : Fin (Ho n).eventCount),
              c n * (aSeed n : ℝ) ≤ (Ho n).time i.succ →
              GeometricCutoffRecord (Ho n).toHistory i (p n) :=
            fun n i hi => recordsK0 n i ((hT₀l n).trans hi)
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            q.delta ((Ho n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) →
          (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((recordsK n i hi).static b).neck.scale =
            ((records (ind n) i).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∃ (κ : ℝ) (ρV : ℕ → ℝ), 0 < κ ∧
            (Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop) ∧
            (∀ᶠ n in atTop, ∀ (j : Fin (Kh n).eventCount) (c : ((Kh n).stage j.castSucc).Carrier)
        (U : Set ((Kh n).stage j.castSucc).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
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
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)) ∧
            (∀ᶠ n in atTop, ∀ (c : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier)
        (U : Set ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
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
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)))))
    (hOpenFJ : HgwResJFOpen_FS F q records ε C1 C2 Ctime a₀ T₀ Qt Nf ζ Rn δ₀ m₀) :
    hgapJF_locCR_KFP F q ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨Phi, hPhi, hphi⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_of_fixedHamiltonIveyRegion.{u}
      (a₀ := 1) one_pos
  have hT₀' : ∀ n, Classical.choose (diagonalPack_nom_CXKN (H := F.tower.history) records
      (fun n => 1 / ((n : ℝ) + 1) ^ 2) Rn ζ δ₀ m₀ (fun n => ⟨by positivity, le_rfl⟩)
      hζ hδ₀ ha₀ (fun _ => 0) hP5L hδq hanti) n ≤ T₀ n := hT₀
  intro A hA ind Ho Tno pTo r hr hlate htime hsmallo hvolo c hc K Kh Tn pT aSeed haT hclock h1
    hsm hT₀l seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii
    hQρ hroom hball hdistσ hfin hlt
  obtain ⟨hK, hDx⟩ :=
    hOpenFJ A hA ind Tno pTo r hr hlate htime hsmallo hvolo aSeed haT hclock h1 hsm
    hT₀l    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii hQρ
    hroom hball hdistσ hfin hlt
  -- D-7：records / J4 / J5 / J8 取 KNOM 的一次 `choose_spec`（固定档 ζ = δ₀ = 1/(n+1)、Rn = n+1、m₀ = n+2）
  obtain ⟨p, recordsK0, hcan0, hδT, haccT, hradT, hordT, -, hJ80, -, -, hnom⟩ :=
    Classical.choose_spec (diagonalPack_nom_CXKN (H := F.tower.history) records
      (fun n => 1 / ((n : ℝ) + 1) ^ 2) Rn ζ δ₀ m₀ (fun n => ⟨by positivity, le_rfl⟩)
      hζ hδ₀ ha₀ (fun _ => 0) hP5L hδq hanti) T₀ hT₀' ind
  -- 元组档 ⇒ 固定 1/(n+1) 档（供 hJ11F / hJ15F / hdistC 等下游使用）
  have hδ := fun n i hi => (hδT n i hi).trans (hδ₀le n)
  have hacc := fun n => (haccT n).trans (hζle n)
  have hrad := fun n => (hRn n).trans (hradT n)
  have hord := fun n => (hm₀ n).trans (hordT n)
  let recordsK : ∀ n (i : Fin (Ho n).eventCount), c n * (aSeed n : ℝ) ≤ (Ho n).time i.succ →
      GeometricCutoffRecord (Ho n).toHistory i (p n) :=
    fun n i hi => recordsK0 n i ((hT₀l n).trans hi)
  have hcan : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow :=
    fun n i hi b => hcan0 n i _ b
  have hJ8 : ∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale :=
    fun n i hi b => hJ80 n i _ b
  have hTnoEq : ∀ n, (Tno n : ℝ) = c n * (Tn n : ℝ) := fun n => by
    have : (Tn n : ℝ) = (Tno n : ℝ) / c n := rfl
    rw [this]; field_simp [(hc n).ne']
  -- D-25-3：J6 欠账落在实际调用处——在 SCRS⁺ 解包的实际 `records` 上同时绑定三项，再喂 J6
  have hwit : ∀ n i hi b, ((recordsK n i hi).static b).neck.scale =
      ((records (ind n) i).static b).neck.scale :=
    fun n i hi b => (hnom n i ((hT₀l n).trans hi)).2.2.2.2.1 b
  have hJ6N : ∀ (n : ℕ) i hi b, max ((n : ℝ) + 1) (Nf n) * max (((n : ℝ) + 1) / c n)
      (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) ≤
      ((recordsK n i hi).static b).neck.scale :=
    j6N_of_recent_aSeed_FS records hrcs hanti hδq ind Nf hTrN hT₀Λ hT₀l hc hTnoEq
      (fun k => (Tno k).2.1) (fun k => htime k) hclock hRr (R := R)
      (fun k => by
        have := sel_orig_of_rescale_P6KT2c q (hc k) (Tno := (Tno k : ℝ)) (hQρ k)
        rw [div_eq_mul_inv] at this
        exact this)
      recordsK hwit
  have hJ6 : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n)
      (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) ≤
      ((recordsK n i hi).static b).neck.scale := fun n i hi b =>
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_trans (div_nonneg (by positivity) (hc n).le) (le_max_left _ _))) (hJ6N n i hi b)
  have hCWS := hK p recordsK hcan hδT haccT hradT hordT hJ8 hwit hJ6N
  obtain ⟨κd, hκd, hvolO⟩ :=
    hJ11F A hA ind Tno pTo r hr hlate htime hsmallo hvolo aSeed haT hclock h1 hsm
    hT₀l    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii hQρ
    hroom hball hdistσ hfin hlt
    p recordsK0 hcan hδ hacc hrad hord hJ8 hwit hJ6
  obtain ⟨κ, ρV, hκ, hρV, hκR, hκRF⟩ :=
    hJ15F A hA ind Tno pTo r hr hlate htime hsmallo hvolo aSeed haT hclock h1 hsm
    hT₀l    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii hQρ
    hroom hball hdistσ hfin hlt
    p recordsK0 hcan hδ hacc hrad hord hJ8 hwit hJ6
  -- 重标度窗口 HI（年龄 `0 + τ`）⇐ 原尺度 records + 初始 HI（同 jointD 映射）
  have hpin : ∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
      InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (0 + τ') x :=
    fun n => (Ho n).toHistory.hpin_rescale_P6X3 (hc n) (records (ind n)) ha₀ (hHI (ind n))
  have hJ16 := ObservedHistory.j16_of_depthExt_HI_J16 Kh Tn aSeed σ haT hsT has pT seedTrace
    y R L hRpos hRr h1 hwin (fun _ => 0) (fun _ => le_rfl) hpin hDx
  have hpinL : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon), v ≤ σ n → (σ n : ℝ) - T / R n ≤ v →
      ∀ x : ((Kh n).stageAt v).Carrier, ∃ a : ℝ, 1 ≤ a ∧
        InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage v) v) a x := by
    intro T hT
    filter_upwards [hwin T hT] with n hn
    intro v _ hv x
    exact ⟨0 + (v : ℝ), by linarith [h1 n], hpin n v x⟩
  have hR1 : ∀ n, 1 ≤ R n := fun n => by
    have := hRr n
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hRr1 : Tendsto (fun n => R n * (fun _ : ℕ => (1 : ℝ)) n ^ 2) atTop atTop := by
    simp only [one_pow, mul_one]
    exact tendsto_atTop_mono hRr (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlateR : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((σ n : ℝ) - T / R n) := by
    intro T hT
    filter_upwards [hwin T hT] with n hn
    have ha1 : (1 : ℝ) ≤ (σ n : ℝ) - T / R n := (h1 n).trans hn
    calc (1 : ℝ) ≤ R n * 1 := by linarith [hR1 n]
      _ ≤ R n * ((σ n : ℝ) - T / R n) := mul_le_mul_of_nonneg_left ha1 (by linarith [hR1 n])
  -- event `hclosG` ⇐ J16 `hscalU` + first exit（同 jointD）
  have hclosG := hclosG_of_firstExit_P6M4 Kh Tn aSeed σ haT hsT has pT seedTrace y R L hRpos
    (fun _ => 1) hL hsm hclock hRr1 hwin hlateR le_rfl hpin hJ16
  -- 条件形 `hdistC`（FINALQ G1）：`R ≤ Q`、`2 < Tn`（原尺度 `2 r² < Tno`）、其余为 ∃ 元组自有数据
  have hRQ : ∀ n, R n ≤ c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹ := by
    intro n
    refine (hQρ n).trans ?_
    rw [RetainedCoreHistory.neckRadius_rescale_inv_sq_P6X (hc n) q]
    have hcT : c n * (Tn n : ℝ) = (Tno n : ℝ) := by
      change c n * ((Tno n : ℝ) / c n) = (Tno n : ℝ)
      have hcne : c n ≠ 0 := (hc n).ne'
      field_simp
    rw [hcT]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hc n).le
  have htimeT : ∀ n, 2 * (1 : ℝ) ^ 2 < (Tn n : ℝ) := by
    intro n
    have h2 := htime n
    have hcn := hc n
    change 2 * (1 : ℝ) ^ 2 < (Tno n : ℝ) / c n
    rw [lt_div_iff₀ hcn]
    change 2 * (1 : ℝ) ^ 2 * (r n ^ 2) < (Tno n : ℝ)
    linarith
  have hdistC := hdistC_final_of_scaleK_P6FQ (K := K) σ y R hfin hRpos (fun n => (hlt n).le) Tn
    aSeed haT hsT has pT seedTrace L hL hroom htimeT hsm hclock hwin
    (fun n i => (records (ind n) i).rescale_P6M (c n) (hc n)) (fun n => div_pos ha₀ (hc n))
    (fun n => (Ho n).hHI_rescale_P6X3 (hc n) (hHI (ind n)))
    (fun n => (Ho n).recordsKRescale_P6X3 (hc n) (recordsK n))
    (fun n => (Ho n).hcanK_rescale_P6X3 (hc n) (recordsK n) (hcan n)) hacc hrad hord
    (fun n => (Ho n).hscaleK_rescale_P6X3 (hc n) (recordsK n) (hJ6 n)) hRQ
    (fun n => max_le (h1 n) (by rw [div_le_iff₀ (hc n)]; linarith [hT₀l n]))
  have hclosGF := ObservedHistory.hclosGF_C_of_depthExt_HI_J16 Kh Tn aSeed σ haT hsT has pT
    seedTrace y R L hRpos hL hwin hdistC hRr h1 (fun _ => 0) (fun _ => le_rfl) hpin hDx
  have hQρF : ∀ n, ((q.rescale_P6N (c n) (hc n)).neckRadius (Tn n) ^ (2 : ℕ))⁻¹ ≤
      c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹ := fun n => by
    rw [RetainedCoreHistory.neckRadius_rescale_inv_sq_P6X (hc n) q,
      (Ho n).mul_rescaleTime_P6X (hc n) (Tno n)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hc n).le
  refine ⟨Ctime₀, Phi, fun n => c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹,
    fun n => max 1 (c n * (aSeed n : ℝ) / c n), fun n => (p n).rescale_P6N (c n) (hc n),
    fun n => q.rescale_P6N (c n) (hc n), fun n => (Ho n).recordsKRescale_P6X3 (hc n) (recordsK n),
    fun n => a₀ / c n, hCt0, fun n => div_pos ha₀ (hc n), hQρF,
    ⟨fun n i => (records (ind n) i).rescale_P6M (c n) (hc n)⟩, hPhi,
    fun n => (Ho n).hHI_rescale_P6X3 (hc n) (hHI (ind n)),
    fun n => (Ho n).hcanK_rescale_P6X3 (hc n) (recordsK n) (hcan n),
    fun n => (Ho n).hδF_rescale_P6X3 (hc n)
      (fun i hi => hδ n i ((hT₀l n).trans hi)), hacc, hrad, hord,
    fun n => (Ho n).hscaleK_rescale_P6X3 (hc n) (recordsK n) (hJ6 n),
    Eventually.of_forall fun n => (Ho n).hbirthA_rescale_P6X3 (hc n) (recordsK n) (hJ8 n),
    fun n i => (Ho n).toHistory.phiAlmostNonnegative_rescale_P6X2 hphi (hc n) (records (ind n)) ha₀
      (hHI (ind n)) (le_max_left _ _) i,
    fun n hK => (Ho n).phiAlmostNonnegative_finalSlab_rescale_P6WR2 hphi (hc n) (records (ind n))
      ha₀ (hHI (ind n)) (le_max_left _ _) hK,
    fun n => (Ho n).eventSlabsDerivT_rescale_P6KT (hc n)
      (GC.LongTime.Ch11.hslabKT_of_supply_P6KT2 hTD le_rfl hanti (fun t ht => q.neckRadius_pos t ht)
        ind (fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹)
        (fun n => (Tno n : ℝ)) (fun _ => le_max_right _ _) n),
    fun n hK => (Ho n).derivativeBoundBefore_finalSlab_min_rescale_P6KT (hc n)
      (tK := (Tno n : ℝ))
      (fun hK' => GC.LongTime.Ch11.finalSlabDerivT_of_supply_P6KT hTD le_rfl (ind n)
        (fun _ ht0 htK => GC.LongTime.Ch11.ceil_of_antitone_P6KT2 hanti
          (fun t ht => q.neckRadius_pos t ht) (le_max_right _ _) ht0 htK.le) hK') hK,
    fun n => max_le (h1 n) (by rw [div_le_iff₀ (hc n)]; linarith [hT₀l n]),
    hCWS, ⟨κd, hκd, hvolK_of_orig_P6CK (Ho := Ho) (c := c) hc σ y R hRpos hvolO⟩,
    ⟨1, one_pos, hpinL⟩, hdistC, ⟨κ, ρV, hκ, hρV, hκR, hκRF⟩, hclosG, hclosGF⟩

/-- final J8 producer（元组档，`_FS`，CH2 ceiling）：见文件头。 -/
theorem hgapJF8_locCR_of_producers_J16_FS_CH2 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (records : GC.LongTime.Ch11.CutoffRecords_C11S F q)
    (hP5L : ∀ (D ε : ℝ) (m : ℕ), 0 < ε → ∃ T : ℝ, ∀ k, ∃ p : CutoffParameters,
      p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧ p.fixed = q.fixed ∧
      p.recenterConstant = q.recenterConstant ∧ D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ε ∧
      m ≤ p.modelOrder ∧ ∃ rs : ∀ i : Fin (F.tower.history k).eventCount,
        T ≤ (F.tower.history k).time i.succ →
        GeometricCutoffRecord (F.tower.history k).toHistory i p,
      (∀ i hi b, GC.LongTime.Ch11.linkedCanonicalWindow_C11E ((rs i hi).static b)) ∧
      ∀ i hi, (rs i hi).nominalRadius = (records k i).nominalRadius ∧
        (rs i hi).delta = (records k i).delta ∧
        (rs i hi).order = (records k i).order ∧
        (∀ α, HEq ((rs i hi).neck α) ((records k i).neck α)) ∧
        (∀ b, ((rs i hi).static b).neck.scale = ((records k i).static b).neck.scale) ∧
        ∀ (b) (z : ThreeBall),
          ((rs i hi).static b).inclusion (((rs i hi).static b).witness.cap z) =
            ((records k i).static b).inclusion (((records k i).static b).witness.cap z))
    {Ctime₀ : ℝ≥0} (hTD : GC.LongTime.Ch11.TimeDerivativeSupply_C11E F q.neckRadius Ctime₀)
    (hCt0 : Ctime₀ ≤ Ctime)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (Nf ζ Rn δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ) (hζ : ∀ n, 0 < ζ n)
    (hζle : ∀ n, ζ n ≤ 1 / ((n : ℝ) + 1)) (hRn : ∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n)
    (hδ₀ : ∀ n, 0 < δ₀ n) (hδ₀le : ∀ n, δ₀ n ≤ 1 / ((n : ℝ) + 1))
    (hm₀ : ∀ n : ℕ, n + 2 ≤ m₀ n)
    {T₀ Qt : ℕ → ℝ}
    (hT₀ : ∀ n, lateThrJF_FS records hP5L hδq hanti ha₀ Rn ζ δ₀ m₀ hζ hδ₀ n ≤ T₀ n)
    (hrcs : GC.LongTime.Ch11.RecentCutoffSupply_C11S records)
    (hTrN : ∀ n, recentThrN_HNS hrcs Nf n ≤ T₀ n)
    (hT₀Λ : ∀ n, lateLambdaThr_P6HA q hδq ≤ T₀ n)
    (hJ11F8 : ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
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
          ∀ (hT₀l : ∀ k, T₀ k ≤ c k * (aSeed k : ℝ)),
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          ∀ (hRpos : ∀ k, 0 < R k), (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl (p6FineEta_C11GT6 ε)
            (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε))
            (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε))
            (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε)).toNNReal (σ k) (y k)) →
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
              8 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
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
          (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
            (σ k : ℝ) < (Kh k).horizon) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → CutoffParameters)
          (recordsK0 : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            GeometricCutoffRecord (Ho n).toHistory i (p n)),
          let recordsK : ∀ n (i : Fin (Ho n).eventCount),
              c n * (aSeed n : ℝ) ≤ (Ho n).time i.succ →
              GeometricCutoffRecord (Ho n).toHistory i (p n) :=
            fun n i hi => recordsK0 n i ((hT₀l n).trans hi)
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            q.delta ((Ho n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) →
          (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((recordsK n i hi).static b).neck.scale =
            ((records (ind n) i).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∃ κd : ℝ, 0 < κd ∧ ∀ D Lv B : ℝ, 0 < D → 0 < Lv → 0 < B → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Ho n).toHistory.stageMetric
            ((Ho n).toHistory.activeStage ((Ho n).unscaleTime_P6X (hc n) (σ n)))
            ((Ho n).unscaleTime_P6X (hc n) (σ n)))
            ((Ho n).uncastRescale_P6CK (hc n) (σ n) (y n)) (D / Real.sqrt (R n / c n)),
        ∀ (v : Icc (0 : ℝ) (Ho n).toHistory.horizon)
          (hvt : v ≤ (Ho n).unscaleTime_P6X (hc n) (σ n)),
          (((Ho n).unscaleTime_P6X (hc n) (σ n) : Icc (0 : ℝ) (Ho n).toHistory.horizon) : ℝ) -
            B / (R n / c n) ≤ v →
        ∀ tr : BackwardPointTrace (Ho n).toHistory ((Ho n).toHistory.activeStage v)
          ((Ho n).toHistory.activeStage ((Ho n).unscaleTime_P6X (hc n) (σ n)))
          ((Ho n).toHistory.activeStage_mono hvt) x,
        ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ Lv →
          (Ho n).toHistory.isParabolicallyRmControlledBall v
            (tr.point ((Ho n).toHistory.activeStage v) le_rfl
              ((Ho n).toHistory.activeStage_mono hvt))
            (ϱ / Real.sqrt (R n / c n)) →
          ENNReal.ofReal (κd * ϱ ^ 3) ≤
            ballVolume (scaleMetric (R n / c n) (div_pos (hRpos n) (hc n))
              ((Ho n).toHistory.stageMetric ((Ho n).toHistory.activeStage v) v))
              (tr.point ((Ho n).toHistory.activeStage v) le_rfl
                ((Ho n).toHistory.activeStage_mono hvt)) ϱ)))
    (hJ15F8 : ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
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
          ∀ (hT₀l : ∀ k, T₀ k ≤ c k * (aSeed k : ℝ)),
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl (p6FineEta_C11GT6 ε)
            (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε))
            (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε))
            (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε)).toNNReal (σ k) (y k)) →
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
              8 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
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
          (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
            (σ k : ℝ) < (Kh k).horizon) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → CutoffParameters)
          (recordsK0 : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            GeometricCutoffRecord (Ho n).toHistory i (p n)),
          let recordsK : ∀ n (i : Fin (Ho n).eventCount),
              c n * (aSeed n : ℝ) ≤ (Ho n).time i.succ →
              GeometricCutoffRecord (Ho n).toHistory i (p n) :=
            fun n i hi => recordsK0 n i ((hT₀l n).trans hi)
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            q.delta ((Ho n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) →
          (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((recordsK n i hi).static b).neck.scale =
            ((records (ind n) i).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∃ (κ : ℝ) (ρV : ℕ → ℝ), 0 < κ ∧
            (Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop) ∧
            (∀ᶠ n in atTop, ∀ (j : Fin (Kh n).eventCount) (c : ((Kh n).stage j.castSucc).Carrier)
        (U : Set ((Kh n).stage j.castSucc).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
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
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)) ∧
            (∀ᶠ n in atTop, ∀ (c : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier)
        (U : Set ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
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
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)))))
    (hOpenF8J : HgwResJF8Open_FS F q records ε C1 C2 Ctime a₀ T₀ Qt Nf ζ Rn δ₀ m₀) :
    hgapJF8_locCR_KFP_CH2 F q (p6FineEta_C11GT6 ε) (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε))
      (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε))
      (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 ε)).toNNReal ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨Phi, hPhi, hphi⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_of_fixedHamiltonIveyRegion.{u}
      (a₀ := 1) one_pos
  let pack := diagonalPack_nom_CXKN (H := F.tower.history) records
      (fun n => 1 / ((n : ℝ) + 1) ^ 2) Rn ζ δ₀ m₀ (fun n => ⟨by positivity, le_rfl⟩)
      hζ hδ₀ ha₀ (fun _ => 0) hP5L hδq hanti
  have hT₀' : ∀ n, Classical.choose pack n ≤ T₀ n := hT₀
  intro A hA ind Ho Tno pTo r hr hlate htime hsmallo hvolo c hc K Kh Tn pT aSeed haT hclock h1
    hsm hT₀l seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii
    hQρ hroom hball hdistσ hfin hlt
  obtain ⟨hK, hDx⟩ :=
    hOpenF8J A hA ind Tno pTo r hr hlate htime hsmallo hvolo aSeed haT hclock h1 hsm
    hT₀l    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii hQρ
    hroom hball hdistσ hfin hlt
  clear hOpenF8J
  -- D-7：records / J4 / J5 / J8 取 KNOM 的一次 `choose_spec`（固定档 ζ = δ₀ = 1/(n+1)、Rn = n+1、m₀ = n+2）
  obtain ⟨p, recordsK0, hcan0, hδT, haccT, hradT, hordT, -, hJ80, -, -, hnom⟩ :=
    Classical.choose_spec pack T₀ hT₀' ind
  clear hT₀ hT₀' pack hP5L
  -- 元组档 ⇒ 固定 1/(n+1) 档（供 hJ11F / hJ15F / hdistC 等下游使用）
  have hδ := fun n i hi => (hδT n i hi).trans (hδ₀le n)
  have hacc := fun n => (haccT n).trans (hζle n)
  have hrad := fun n => (hRn n).trans (hradT n)
  have hord := fun n => (hm₀ n).trans (hordT n)
  let recordsK : ∀ n (i : Fin (Ho n).eventCount), c n * (aSeed n : ℝ) ≤ (Ho n).time i.succ →
      GeometricCutoffRecord (Ho n).toHistory i (p n) :=
    fun n i hi => recordsK0 n i ((hT₀l n).trans hi)
  have hcan : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow :=
    fun n i hi b => hcan0 n i _ b
  have hJ8 : ∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale :=
    fun n i hi b => hJ80 n i _ b
  have hTnoEq : ∀ n, (Tno n : ℝ) = c n * (Tn n : ℝ) :=
    fun n => ((Ho n).mul_rescaleTime_P6X (hc n) (Tno n)).symm
  -- D-25-3：J6 欠账落在实际调用处——在 SCRS⁺ 解包的实际 `records` 上同时绑定三项，再喂 J6
  have hwit : ∀ n i hi b, ((recordsK n i hi).static b).neck.scale =
      ((records (ind n) i).static b).neck.scale :=
    fun n i hi b => (hnom n i ((hT₀l n).trans hi)).2.2.2.2.1 b
  have hJ6N : ∀ (n : ℕ) i hi b, max ((n : ℝ) + 1) (Nf n) * max (((n : ℝ) + 1) / c n)
      (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) ≤
      ((recordsK n i hi).static b).neck.scale :=
    j6N_of_recent_aSeed_FS (T₀ := T₀) (c := c) (aS := fun k => (aSeed k : ℝ))
      (Tn := fun k => (Tn k : ℝ)) (Tno := fun k => (Tno k : ℝ))
      records hrcs hanti hδq ind Nf hTrN hT₀Λ hT₀l hc hTnoEq
      (fun k => (Tno k).2.1) (fun k => htime k) hclock hRr (R := R)
      (fun k => by
        have := sel_orig_of_rescale_P6KT2c q (hc k) (Tno := (Tno k : ℝ)) (hQρ k)
        rw [div_eq_mul_inv] at this
        exact this)
      recordsK hwit
  have hJ6 : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n)
      (max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹) ≤
      ((recordsK n i hi).static b).neck.scale := fun n i hi b =>
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_trans (div_nonneg (Nat.cast_add_one_pos n).le (hc n).le) (le_max_left _ _))) (hJ6N n i hi b)
  obtain ⟨κd, hκd, hvolO⟩ :=
    hJ11F8 A hA ind Tno pTo r hr hlate htime hsmallo hvolo aSeed haT hclock h1 hsm
    hT₀l    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii hQρ
    hroom hball hdistσ hfin hlt
    p recordsK0 hcan hδ hacc hrad hord hJ8 hwit hJ6
  clear hJ11F8
  obtain ⟨κ, ρV, hκ, hρV, hκR, hκRF⟩ :=
    hJ15F8 A hA ind Tno pTo r hr hlate htime hsmallo hvolo aSeed haT hclock h1 hsm
    hT₀l    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hroomT hradii hQρ
    hroom hball hdistσ hfin hlt
    p recordsK0 hcan hδ hacc hrad hord hJ8 hwit hJ6
  clear hJ15F8
  -- 重标度窗口 HI（年龄 `0 + τ`）⇐ 原尺度 records + 初始 HI（同 jointD 映射）
  have hpin : ∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
      InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (0 + τ') x :=
    fun n => (Ho n).toHistory.hpin_rescale_P6X3 (hc n) (records (ind n)) ha₀ (hHI (ind n))
  have hpinL : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon), v ≤ σ n → (σ n : ℝ) - T / R n ≤ v →
      ∀ x : ((Kh n).stageAt v).Carrier, ∃ a : ℝ, 1 ≤ a ∧
        InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage v) v) a x := by
    intro T hT
    filter_upwards [hwin T hT] with n hn
    intro v _ hv x
    exact ⟨0 + (v : ℝ), by
      simpa only [zero_add] using (h1 n).trans (hn.trans hv), hpin n v x⟩
  have hR1 : ∀ n, 1 ≤ R n :=
    fun n => (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (hRr n)
  have hRr1 : Tendsto (fun n => R n * (fun _ : ℕ => (1 : ℝ)) n ^ 2) atTop atTop := by
    simp only [one_pow, mul_one]
    exact tendsto_atTop_mono hRr (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlateR : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((σ n : ℝ) - T / R n) := by
    intro T hT
    filter_upwards [hwin T hT] with n hn
    have ha1 : (1 : ℝ) ≤ (σ n : ℝ) - T / R n := (h1 n).trans hn
    calc (1 : ℝ) ≤ R n * 1 := by simpa only [mul_one] using hR1 n
      _ ≤ R n * ((σ n : ℝ) - T / R n) :=
        mul_le_mul_of_nonneg_left ha1 (hRpos n).le
  -- event `hclosG` ⇐ J16 `hscalU` + first exit（同 jointD）
  have hclosG := hclosG_of_firstExit_P6M4 (a₀ := 0) Kh Tn aSeed σ haT hsT has pT seedTrace y R L
    hRpos (fun _ => 1) hL hsm hclock hRr1 hwin hlateR le_rfl hpin
    (ObservedHistory.j16_of_depthExt_HI_J16 Kh Tn aSeed σ haT hsT has pT seedTrace
      y R L hRpos hRr h1 hwin (fun _ => 0) (fun _ => le_rfl) hpin hDx)
  -- 条件形 `hdistC`（FINALQ G1）：`R ≤ Q`、`2 < Tn`（原尺度 `2 r² < Tno`）、其余为 ∃ 元组自有数据
  have hRQ : ∀ n, R n ≤ c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹ := by
    intro n
    refine (hQρ n).trans ?_
    rw [RetainedCoreHistory.neckRadius_rescale_inv_sq_P6X (hc n) q]
    rw [← hTnoEq n]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hc n).le
  have htimeT : ∀ n, 2 * (1 : ℝ) ^ 2 < (Tn n : ℝ) := by
    intro n
    change 2 * (1 : ℝ) ^ 2 < (Tno n : ℝ) / c n
    rw [lt_div_iff₀ (hc n)]
    simpa only [one_pow, mul_one] using htime n
  have hdistC := hdistC_final_of_scaleK_P6FQ (K := K)
    (pF := fun n => q.rescale_P6N (c n) (hc n)) (a₀ := fun n => a₀ / c n)
    (p := fun n => (p n).rescale_P6N (c n) (hc n))
    (T₀ := fun n => max 1 (c n * (aSeed n : ℝ) / c n))
    (Q := fun n => c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹)
    σ y R hfin hRpos (fun n => (hlt n).le) Tn
    aSeed haT hsT has pT seedTrace L hL hroom htimeT hsm hclock hwin
    (fun n i => (records (ind n) i).rescale_P6M (c n) (hc n)) (fun n => div_pos ha₀ (hc n))
    (fun n => (Ho n).hHI_rescale_P6X3 (hc n) (hHI (ind n)))
    (fun n => (Ho n).recordsKRescale_P6X3 (hc n) (recordsK n))
    (fun n => (Ho n).hcanK_rescale_P6X3 (hc n) (recordsK n) (hcan n)) hacc hrad hord
    (fun n => (Ho n).hscaleK_rescale_P6X3 (hc n) (recordsK n) (hJ6 n)) hRQ
    (fun n => max_le (h1 n) (by rw [div_le_iff₀ (hc n)]; exact le_of_eq (mul_comm _ _)))
  have hclosGF := ObservedHistory.hclosGF_C_of_depthExt_HI_J16 Kh Tn aSeed σ haT hsT has pT
    seedTrace y R L hRpos hL hwin hdistC hRr h1 (fun _ => 0) (fun _ => le_rfl) hpin hDx
  have hQρF : ∀ n, ((q.rescale_P6N (c n) (hc n)).neckRadius (Tn n) ^ (2 : ℕ))⁻¹ ≤
      c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹ := fun n => by
    rw [RetainedCoreHistory.neckRadius_rescale_inv_sq_P6X (hc n) q,
      (Ho n).mul_rescaleTime_P6X (hc n) (Tno n)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hc n).le
  exact ⟨Ctime₀, Phi, fun n => c n * max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹,
    fun n => max 1 (c n * (aSeed n : ℝ) / c n), fun n => (p n).rescale_P6N (c n) (hc n),
    fun n => q.rescale_P6N (c n) (hc n), fun n => (Ho n).recordsKRescale_P6X3 (hc n) (recordsK n),
    fun n => a₀ / c n, hCt0, fun n => div_pos ha₀ (hc n), hQρF,
    ⟨fun n i => (records (ind n) i).rescale_P6M (c n) (hc n)⟩, hPhi,
    fun n => (Ho n).hHI_rescale_P6X3 (hc n) (hHI (ind n)),
    fun n => (Ho n).hcanK_rescale_P6X3 (hc n) (recordsK n) (hcan n),
    fun n => (Ho n).hδF_rescale_P6X3 (hc n)
      (fun i hi => hδ n i ((hT₀l n).trans hi)), hacc, hrad, hord,
    fun n => (Ho n).hscaleK_rescale_P6X3 (hc n) (recordsK n) (hJ6 n),
    Eventually.of_forall fun n => (Ho n).hbirthA_rescale_P6X3 (hc n) (recordsK n) (hJ8 n),
    fun n i => (Ho n).toHistory.phiAlmostNonnegative_rescale_P6X2 hphi (hc n) (records (ind n)) ha₀
      (hHI (ind n)) (le_max_left _ _) i,
    fun n hK => (Ho n).phiAlmostNonnegative_finalSlab_rescale_P6WR2 hphi (hc n) (records (ind n))
      ha₀ (hHI (ind n)) (le_max_left _ _) hK,
    fun n => (Ho n).eventSlabsDerivT_rescale_P6KT (hc n)
      (GC.LongTime.Ch11.hslabKT_of_supply_P6KT2 hTD le_rfl hanti (fun t ht => q.neckRadius_pos t ht)
        ind (fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹)
        (fun n => (Tno n : ℝ)) (fun _ => le_max_right _ _) n),
    fun n hK => (Ho n).derivativeBoundBefore_finalSlab_min_rescale_P6KT (hc n)
      (tK := (Tno n : ℝ))
      (fun hK' => GC.LongTime.Ch11.finalSlabDerivT_of_supply_P6KT hTD le_rfl (ind n)
        (fun _ ht0 htK => GC.LongTime.Ch11.ceil_of_antitone_P6KT2 hanti
          (fun t ht => q.neckRadius_pos t ht) (le_max_right _ _) ht0 htK.le) hK') hK,
    fun n => max_le (h1 n) (by rw [div_le_iff₀ (hc n)]; exact le_of_eq (mul_comm _ _)),
    hK p recordsK hcan hδT haccT hradT hordT hJ8 hwit hJ6N,
    ⟨κd, hκd, hvolK_of_orig_P6CK (Ho := Ho) (c := c) hc σ y R hRpos hvolO⟩,
    ⟨1, one_pos, hpinL⟩, hdistC, ⟨κ, ρV, hκ, hρV, hκR, hκRF⟩, hclosG, hclosGF⟩

end ObservedHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
