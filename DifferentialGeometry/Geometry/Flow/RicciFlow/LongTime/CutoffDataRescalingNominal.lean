module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckSeparation

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.recordsKRescale_factor (K : Surgery.Topology.RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)
    {p q : Surgery.Topology.CutoffParameters} {T₀ : ℝ}
    (recordsK : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ →
      Surgery.Topology.GeometricCutoffRecord K.toHistory i p)
    (recs : ∀ i : Fin K.eventCount, Surgery.Topology.GeometricCutoffRecord K.toHistory i q)
    (hrp : ∀ (i : Fin K.eventCount) (hi : T₀ ≤ K.time i.succ),
      (recordsK i hi).nominalRadius =
        (recs i).nominalRadius ∧
      (recordsK i hi).delta =
        (recs i).delta ∧
      (recordsK i hi).order =
        (recs i).order ∧
      (∀ α, HEq ((recordsK i hi).neck α) ((recs i).neck α)) ∧
      (∀ b, ((recordsK i hi).static b).neck.scale =
        ((recs i).static b).neck.scale) ∧
      ∀ (b) (z : Topology.Manifold.ThreeBall),
        ((recordsK i hi).static b).inclusion
            (((recordsK i hi).static b).witness.cap z) =
          ((recs i).static b).inclusion
            (((recs i).static b).witness.cap z))
    (i : Fin (K.rescale c hc).eventCount)
    (hi : max 1 (T₀ / c) ≤ (K.rescale c hc).time i.succ) :
    (∀ h, (K.recordsKRescale hc recordsK i hi).nominalRadius h =
      (recs i).nominalRadius h / Real.sqrt c) ∧
    (K.recordsKRescale hc recordsK i hi).delta = (recs i).delta ∧
    (K.recordsKRescale hc recordsK i hi).order = (recs i).order ∧
    (∀ α, ((K.recordsKRescale hc recordsK i hi).neck α).scale =
      c * ((recs i).neck α).scale) ∧
    (∀ b, ((K.recordsKRescale hc recordsK i hi).static b).neck.scale =
      c * ((recs i).static b).neck.scale) := by
  have hi0 : T₀ ≤ K.time i.succ := DifferentialGeometry.Analysis.le_of_max_one_div_le_div hc (t := K.time i.succ) hi
  obtain ⟨hnom, hdel, hord, -, hsc, -⟩ := hrp i hi0
  refine ⟨fun h => ?_, hdel, hord, fun α => ?_, fun b => ?_⟩
  · exact congrArg (fun z => z / Real.sqrt c) (congrFun hnom h)
  · have hn : (K.recordsKRescale hc recordsK i hi).nominalRadius ⟨α⟩ =
        (recs i).nominalRadius ⟨α⟩ / Real.sqrt c :=
      congrArg (fun z => z / Real.sqrt c) (congrFun hnom ⟨α⟩)
    rw [(K.recordsKRescale hc recordsK i hi).scale_eq α, (recs i).scale_eq α, hn, div_pow,
      Real.sq_sqrt hc.le, inv_div, div_eq_mul_inv]
  · have h1 := ((recordsK i hi0).static b).rescale_scale c hc
    exact h1.trans (congrArg (fun z => c * z) (hsc b))

end RetainedCoreHistory

theorem hnomId_rescale {Ko : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {c : ℕ → ℝ} {hc : ∀ n, 0 < c n}
    {T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters} {q q' : Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i (p n))
    (recsO : ∀ n (i : Fin (Ko n).eventCount), Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i q)
    (hrp : ∀ n (i : Fin (Ko n).eventCount) (hi : T₀ n ≤ (Ko n).time i.succ),
      (recordsK n i hi).nominalRadius =
        (recsO n i).nominalRadius ∧
      (recordsK n i hi).delta =
        (recsO n i).delta ∧
      (recordsK n i hi).order =
        (recsO n i).order ∧
      (∀ α, HEq ((recordsK n i hi).neck α) ((recsO n i).neck α)) ∧
      (∀ b, ((recordsK n i hi).static b).neck.scale =
        ((recsO n i).static b).neck.scale) ∧
      ∀ (b) (z : Topology.Manifold.ThreeBall),
        ((recordsK n i hi).static b).inclusion
            (((recordsK n i hi).static b).witness.cap z) =
          ((recsO n i).static b).inclusion
            (((recsO n i).static b).witness.cap z))
    (recsN : ∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount),
      Surgery.Topology.GeometricCutoffRecord ((Ko n).rescale (c n) (hc n)).toHistory i q')
    (hrecsN : ∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount) h,
      (recsN n i).nominalRadius h = (recsO n i).nominalRadius h / Real.sqrt (c n)) :
    ∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount)
      (hi : max 1 (T₀ n / c n) ≤ ((Ko n).rescale (c n) (hc n)).time i.succ) h,
      ((Ko n).recordsKRescale (hc n) (recordsK n) i hi).nominalRadius h =
        (recsN n i).nominalRadius h := fun n i hi h =>
  ((Ko n).recordsKRescale_factor (hc n) (recordsK n) (recsO n) (hrp n) i hi).1 h |>.trans
    (hrecsN n i h).symm

theorem KdataRescale_nominal :
    ∃ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧
    ∀ (Ko : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
      (Ctime₀ : ℝ≥0) (Q T₀ : ℕ → ℝ) (p pF : ℕ → Surgery.Topology.CutoffParameters)
      (recordsK : ∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i (p n))
      (a₀ : ℕ → ℝ),
      (recordsF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i (pF n)) →
      (∀ n, 0 < a₀ n) →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((Ko n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((Ko n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
        (pF n).delta ((Ko n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤
        ((recordsK n i hi).static b).neck.scale) →
      (∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n, (Ko n).EventSlabsDerivative Ctime₀ (Q n) (Fin.last (Ko n).eventCount)) →
      (∀ n (i : Fin (Ko n).eventCount) (hi : T₀ n ≤ (Ko n).time i.succ),
        (recordsK n i hi).nominalRadius =
          (recordsF n i).nominalRadius ∧
        (recordsK n i hi).delta =
          (recordsF n i).delta ∧
        (recordsK n i hi).order =
          (recordsF n i).order ∧
        (∀ α, HEq ((recordsK n i hi).neck α) ((recordsF n i).neck α)) ∧
        (∀ b, ((recordsK n i hi).static b).neck.scale =
          ((recordsF n i).static b).neck.scale) ∧
        ∀ (b) (z : Topology.Manifold.ThreeBall),
          ((recordsK n i hi).static b).inclusion
              (((recordsK n i hi).static b).witness.cap z) =
            ((recordsF n i).static b).inclusion
              (((recordsF n i).static b).witness.cap z)) →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion (((Ko n).rescale (c n) (hc n)).initialMetric 0)
          (a₀ n / c n) x ∧
        -3 / (a₀ n / c n) ≤
          metricScalarAt (((Ko n).rescale (c n) (hc n)).initialMetric 0) x) ∧
      (∀ n i hi b,
        (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).hasCanonicalWindow) ∧
      (∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount),
        max 1 (T₀ n / c n) ≤ ((Ko n).rescale (c n) (hc n)).time i.succ →
        ((pF n).rescale (c n) (hc n)).delta (((Ko n).rescale (c n) (hc n)).time i.succ) ≤
          1 / ((n : ℝ) + 1)) ∧
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (c n * Q n) ≤
        (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).neck.scale) ∧
      (∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n / c n *
        (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).neck.scale) ∧
      (∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount), Perelman.PhiAlmostNonnegative
        (((Ko n).rescale (c n) (hc n)).toHistory.event i).incoming.flow
        (Ico (((Ko n).rescale (c n) (hc n)).time i.castSucc)
          (((Ko n).rescale (c n) (hc n)).time i.succ) ∩ Ici (max 1 (T₀ n / c n))) phi) ∧
      (∀ n, ((Ko n).rescale (c n) (hc n)).EventSlabsDerivative Ctime₀ (c n * Q n)
        (Fin.last ((Ko n).rescale (c n) (hc n)).eventCount)) ∧
      (∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount)
        (hi : max 1 (T₀ n / c n) ≤ ((Ko n).rescale (c n) (hc n)).time i.succ),
        (∀ h, ((Ko n).recordsKRescale (hc n) (recordsK n) i hi).nominalRadius h =
          (recordsF n i).nominalRadius h / Real.sqrt (c n)) ∧
        ((Ko n).recordsKRescale (hc n) (recordsK n) i hi).delta = (recordsF n i).delta ∧
        ((Ko n).recordsKRescale (hc n) (recordsK n) i hi).order = (recordsF n i).order ∧
        (∀ α, (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).neck α).scale =
          c n * ((recordsF n i).neck α).scale) ∧
        (∀ b, (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).neck.scale =
          c n * ((recordsF n i).static b).neck.scale)) := by
  obtain ⟨Phi, hPhi, H⟩ := KdataRescale.{u}
  refine ⟨Phi, hPhi, ?_⟩
  intro Ko c hc Ctime₀ Q T₀ p pF recordsK a₀ recordsF ha₀ hHI hcanK hδF hscaleK hbirthA hslabK hrp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    H Ko c hc Ctime₀ Q T₀ p pF recordsK a₀ recordsF ha₀ hHI hcanK hδF hscaleK hbirthA hslabK
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    fun n i hi => (Ko n).recordsKRescale_factor (hc n) (recordsK n) (recordsF n) (hrp n) i hi⟩

theorem hdistC_of_native_rescale (Ko : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n) {T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters} {q : Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i (p n))
    (recsO : ∀ n (i : Fin (Ko n).eventCount), Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i q)
    (hrp : ∀ n (i : Fin (Ko n).eventCount) (hi : T₀ n ≤ (Ko n).time i.succ),
      (recordsK n i hi).nominalRadius =
          (recsO n i).nominalRadius ∧
        (recordsK n i hi).delta =
          (recsO n i).delta ∧
        (recordsK n i hi).order =
          (recsO n i).order ∧
        (∀ α, HEq ((recordsK n i hi).neck α) ((recsO n i).neck α)) ∧
        (∀ b, ((recordsK n i hi).static b).neck.scale =
          ((recsO n i).static b).neck.scale) ∧
        ∀ (b) (z : Topology.Manifold.ThreeBall),
          ((recordsK n i hi).static b).inclusion
              (((recordsK n i hi).static b).witness.cap z) =
            ((recsO n i).static b).inclusion
              (((recsO n i).static b).witness.cap z))
    {j : ∀ n, Fin ((Ko n).rescale (c n) (hc n)).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, ((Ko n).rescale (c n) (hc n)).time (j n).castSucc < t n) (htj : ∀ n, t n < ((Ko
      n).rescale (c n) (hc n)).time (j n).succ)
    (σ : ∀ n, Icc (0 : ℝ) ((Ko n).rescale (c n) (hc n)).toHistory.horizon) (y : ∀ n, (((Ko
      n).rescale (c n) (hc n)).toHistory.stageAt (σ
        n)).Carrier)
    (R : ℕ → ℝ) (hσ : ∀ n, (σ n : ℝ) = t n) (hRpos : ∀ n, 0 < R n)
    (d : DifferentialGeometry.RicciFlow.LongTime.NoncollapsedCanonicalHypotheses (fun n => ((Ko n).rescale (c n) (hc n)).toHistory) σ
      y R
      hRpos)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) ((Ko n).rescale (c n) (hc n)).toHistory.horizon) (haT : ∀ n,
      aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, (((Ko n).rescale (c n) (hc n)).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace ((Ko n).rescale (c n) (hc n)).toHistory (((Ko
      n).rescale (c n) (hc n)).toHistory.activeStage (aSeed n))
      (((Ko n).rescale (c n) (hc n)).toHistory.activeStage (Tn n)) (((Ko n).rescale (c n)
        (hc n)).toHistory.activeStage_mono (haT n)) (pT n))
    (r L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hroom : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (htime : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature ((Ko n).rescale (c n) (hc
      n)).toHistory (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hcanK : ∀ n i hi b,
      (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, ((p n).rescale (c n) (hc n)).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ ((p n).rescale (c n) (hc n)).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ ((p n).rescale (c n) (hc n)).modelOrder)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, max 1 (T₀ n / c n) ≤ (σ n : ℝ) - B / R n)
    (hTn : Tendsto (fun n => (Tn n : ℝ)) atTop atTop)
    (hsel4 : ∀ n, R n ≤ (d.native.params.neckRadius (Tn n) ^ 2)⁻¹)
    (hδK : ∃ Tδ : ℝ, ∀ (n : ℕ) (τ : ℝ), Tδ ≤ τ →
      ((p n).rescale (c n) (hc n)).recenterConstant *
        ((p n).rescale (c n) (hc n)).delta τ ≤ 1 / 2)
    (hdS : ∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount) h,
      (d.native.records n i).nominalRadius h = (recsO n i).nominalRadius h / Real.sqrt (c n)) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, ((Ko n).rescale (c n) (hc n)).toHistory.isTracedRegion (σ n) (y n)
        (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf (((Ko n).rescale (c n) (hc n)).toHistory.stageMetric (((Ko
        n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ
          n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) ((Ko n).rescale (c n) (hc n)).toHistory.horizon) (hav : aSeed n ≤ v)
        (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace ((Ko n).rescale (c n) (hc n)).toHistory (((Ko n).rescale (c
        n) (hc n)).toHistory.activeStage v) (((Ko n).rescale (c n) (hc
        n)).toHistory.activeStage (σ n))
          (((Ko n).rescale (c n) (hc n)).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (((Ko n).rescale (c n) (hc n)).toHistory.stageMetric (((Ko
          n).rescale (c n) (hc n)).toHistory.activeStage v) v)
            ((seedTrace n).point (((Ko n).rescale (c n) (hc n)).toHistory.activeStage v) (((Ko
              n).rescale (c n) (hc n)).toHistory.activeStage_mono
                hav)
              (((Ko n).rescale (c n) (hc n)).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point (((Ko n).rescale (c n) (hc n)).toHistory.activeStage v) le_rfl (((Ko
              n).rescale (c n) (hc n)).toHistory.activeStage_mono
                hvs)) ≤
          riemannianEDistOf (((Ko n).rescale (c n) (hc n)).toHistory.stageMetric (((Ko
            n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point (((Ko n).rescale (c n) (hc n)).toHistory.activeStage (σ n))
                (((Ko n).rescale (c n) (hc n)).toHistory.activeStage_mono (has n))
                (((Ko n).rescale (c n) (hc n)).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)) := by
  exact hdistC_of_native (K := fun n => (Ko n).rescale (c n) (hc n)) hjt htj σ y R hσ
    hRpos d Tn aSeed haT hsT has pT seedTrace r L hL hroom htime hsmall hclock hRr
    (T₀ := fun n => max 1 (T₀ n / c n)) (p := fun n => (p n).rescale (c n) (hc n))
    (fun n => (Ko n).recordsKRescale (hc n) (recordsK n))
    hcanK hacc hrad hord hT₀ hTn hsel4 hδK
    (hnomId_rescale recordsK recsO hrp (fun n i => d.native.records n i) hdS)

end DifferentialGeometry.RicciFlow.LongTime
