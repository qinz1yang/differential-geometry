module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedTermCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaVolumeRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataRescaling

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6CoarseC_eq p6FineEta p6FineEta_pos p6FineEta_le)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def canonicalResidualAtHorizonWithSpatialWitnessCeiling
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (εH C1H C2H : ℝ) (CtimeH : ℝ≥0) (εC C1C C2C : ℝ) (CtimeC : ℝ≥0)
    (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) (coef : ℝ)
    (region :
      (q : Surgery.Topology.CutoffParameters) → (T₀ : ℕ → ℝ) → (a₀ : ℝ) →
      (Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) → (c : ℕ → ℝ) → (hc : ∀ k, 0 < c k) →
      (σ : ∀ k, Icc (0 : ℝ) (((Ho k).rescale (c k) (hc k)).toHistory).horizon) →
      (y : ∀ k, ((((Ho k).rescale (c k) (hc k)).toHistory).stageAt (σ k)).Carrier) →
      (R : ℕ → ℝ) → (hRpos : ∀ k, 0 < R k) → (Qs : ℕ → ℝ) →
      (p : ℕ → Surgery.Topology.CutoffParameters) →
      (recordsK : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)) → Prop) : Prop :=
  (∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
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
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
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
        let M := fun k => (Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k);
        let pt := fun k => (seedTrace k).point ((Kh k).activeStage (σ k))
          ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k));
        let ρ := fun k => riemannianEDistOf (M k) (pt k) (y k);
          (∀ k, R k =
            metricScalarAt (M k) (y k)) →
          ∀ (hRpos : ∀ k, 0 < R k), (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl εH C1H C2H CtimeH (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
            let Mv := (Kh k).stageMetric ((Kh k).activeStage v) v;
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf Mv
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                ρ k +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              coef * R k ≤ metricScalarAt Mv z →
              (Kh k).HasSpatialCanonicalTimeControl εC C1C C2C CtimeC v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
          (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          (∀ k, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ σ k - L k ^ 2 / R k) →
          (∀ k, y k ∈ riemannianBallOf (M k)
            (pt k) ((A + 1) * 1)) →
          (∀ᶠ k in atTop,
            ρ k +
              ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3) * 1)) →
          (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
            (σ k : ℝ) < (Kh k).horizon) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
∀ (p : ℕ → Surgery.Topology.CutoffParameters)
          (recordsK : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)),
(∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            q.delta ((Ho n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) →
          (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          region q T₀ a₀ Ho c hc σ y R hRpos Qs p recordsK)

def spatialWitnessBallVolumeLowerBound
    (T₀ : ℕ → ℝ)
    (Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (σ : ∀ k, Icc (0 : ℝ) (((Ho k).rescale (c k) (hc k)).toHistory).horizon)
    (y : ∀ k, ((((Ho k).rescale (c k) (hc k)).toHistory).stageAt (σ k)).Carrier)
    (R : ℕ → ℝ) (hRpos : ∀ k, 0 < R k) (Qs : ℕ → ℝ)
    (p : ℕ → Surgery.Topology.CutoffParameters)
    (recordsK : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)) : Prop :=
((∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∃ κd : ℝ, 0 < κd ∧ ∀ D Lv B : ℝ, 0 < D → 0 < Lv → 0 < B → ∀ᶠ n in atTop,
        let u := (Ho n).unscaleTime (hc n) (σ n);
        let au := (Ho n).toHistory.activeStage u;
        ∀ x ∈ riemannianBallOf ((Ho n).toHistory.stageMetric
            au
            u)
            ((Ho n).uncastRescale (hc n) (σ n) (y n)) (D / Real.sqrt (R n / c n)),
        ∀ (v : Icc (0 : ℝ) (Ho n).toHistory.horizon)
          (hvt : v ≤ u),
          let av := (Ho n).toHistory.activeStage v;
          let am := (Ho n).toHistory.activeStage_mono hvt;
          ((u : Icc (0 : ℝ) (Ho n).toHistory.horizon) : ℝ) -
            B / (R n / c n) ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Ho n).toHistory av
          au
          am x,
        ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ Lv →
          (Ho n).toHistory.isParabolicallyRmControlledBall v
            (tr.point av le_rfl
              am)
            (ϱ / Real.sqrt (R n / c n)) →
          ENNReal.ofReal (κd * ϱ ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (R n / c n) (div_pos (hRpos n) (hc n))
              ((Ho n).toHistory.stageMetric av v))
              (tr.point av le_rfl
                am) ϱ))

def spatialWitnessRecordConditions
    (T₀ : ℕ → ℝ)
    (Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (σ : ∀ k, Icc (0 : ℝ) (((Ho k).rescale (c k) (hc k)).toHistory).horizon)
    (y : ∀ k, ((((Ho k).rescale (c k) (hc k)).toHistory).stageAt (σ k)).Carrier)
    (R : ℕ → ℝ) (Qs : ℕ → ℝ)
    (p : ℕ → Surgery.Topology.CutoffParameters)
    (recordsK : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)) : Prop :=
  let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
  let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
((∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) ∧
          (∀ (n : ℕ) (yG' : ((K n).stage (Fin.last (K n).eventCount)).Carrier),
        HEq (y n) yG' →
        ¬ (∃ (i : Fin (K n).eventCount)
        (hi : max 1 (T₀ n / c n) ≤ (K n).time i.succ)
        (hl : i.succ ≤ Fin.last (K n).eventCount)
        (A : Surgery.Topology.BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl yG')
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        let rr := ((Ho n).recordsKRescale (hc n) (recordsK n) i hi);
        A.point i.succ le_rfl hl =
          (rr.static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          (σ n : ℝ) - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) *
              ((rr.static b).neck.scale)⁻¹))) ∧
          (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
            ∀ T : ℝ, 0 < T → ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T)

def canonicalDepthCrossingResidualAtHorizonWithFourfoldCurvatureLowerBound
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) : Prop :=
  canonicalResidualAtHorizonWithSpatialWitnessCeiling F q ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt a₀ (4 : ℝ)
    (fun _ T₀' _ Ho c hc σ y R hRpos Qs p recordsK =>
      spatialWitnessBallVolumeLowerBound T₀' Ho c hc σ y R hRpos Qs p recordsK) ∧
  canonicalResidualAtHorizonWithSpatialWitnessCeiling F q ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt a₀ (4 : ℝ)
    (fun _ T₀' _ Ho c hc σ y R _ Qs p recordsK =>
      spatialWitnessRecordConditions T₀' Ho c hc σ y R Qs p recordsK)

def HgwRes
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) : Prop :=
  canonicalResidualAtHorizonWithSpatialWitnessCeiling F q (LongTime.p6FineEta ε) (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)) (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)) ((LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)).toNNReal) ε C1 C2 Ctime T₀ Qt a₀ (8 : ℝ)
    (fun _ T₀' _ Ho c hc σ y R hRpos Qs p recordsK =>
      spatialWitnessBallVolumeLowerBound T₀' Ho c hc σ y R hRpos Qs p recordsK) ∧
  canonicalResidualAtHorizonWithSpatialWitnessCeiling F q (LongTime.p6FineEta ε) (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)) (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)) ((LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)).toNNReal) ε C1 C2 Ctime T₀ Qt a₀ (8 : ℝ)
    (fun _ T₀' _ Ho c hc σ y R _ Qs p recordsK =>
      spatialWitnessRecordConditions T₀' Ho c hc σ y R Qs p recordsK)



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
