module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowPrefixSequences
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualFromEventSlots
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedEventWindowDriverResidualRates

@[expose] public section

section


set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (DepthExtendable)

def DriverResidualEstimateWithSequenceRates {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) : Prop :=
  ∀ (Nf ζ Rn δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ), (∀ n, 0 < ζ n) → (∀ n, 0 < δ₀ n) →
    (∀ n : ℕ, ζ n ≤ 1 / ((n : ℝ) + 1)) → (∀ n : ℕ, δ₀ n ≤ 1 / ((n : ℝ) + 1)) →
    (∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n) → (∀ n : ℕ, n + 2 ≤ m₀ n) →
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
          (∀ n : ℕ, (qK n).modelAccuracy ≤ ζ n) ∧
          (∀ n : ℕ, Rn n ≤ (qK n).modelRadius) ∧
          (∀ n : ℕ, m₀ n ≤ (qK n).modelOrder) ∧
          eventSlotResidual K σ y R ∧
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
          (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀K n) x ∧
            -3 / a₀K n ≤ metricScalarAt ((K n).initialMetric 0) x) ∧
          (∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
            (q.rescale (c n) (hc n)).delta ((K n).time i.succ) ≤ δ₀ n) ∧
          (∀ (n : ℕ) i hi b, max ((n : ℝ) + 1) (Nf n) * max ((n : ℝ) + 1) (Q n) ≤
            ((recordsK n i hi).static b).neck.scale) ∧
          (∀ n i hi b,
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

def DriverResidualEstimateWithUniformRates {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) : Prop :=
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
          eventSlotResidual K σ y R ∧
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
          (∀ (j : ∀ k, Fin (K k).eventCount) (_hjt : ∀ k, (K k).time (j k).castSucc < (σ k : ℝ))
            (_htj : ∀ k, (σ k : ℝ) < (K k).time (j k).succ)
            (yG : ∀ k, ((K k).stage (j k).castSucc).Carrier), (∀ k, HEq (y k) (yG k)) →
            ∀ n, ¬ ∃ (i : Fin ((K n).prefixAt (j n).castSucc).eventCount)
              (hi : T₀K n ≤ ((K n).prefixAt (j n).castSucc).time i.succ)
              (hl : i.succ ≤ Fin.last ((K n).prefixAt (j n).castSucc).eventCount)
              (A' : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (j n).castSucc).toHistory i.succ
                (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) hl (yG n))
              (b : (((K n).prefixAt (j n).castSucc).toHistory.event i).RetainedBoundaryIndex)
              (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (qK n).modelRadius),
              A'.point i.succ le_rfl hl =
                  (((K n).prefixLateRecords (j n).castSucc (recordsK n) i hi).static
                    b).window x ∧
                ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
                (σ n : ℝ) - ((K n).prefixAt (j n).castSucc).time i.succ ≤
                  (1 - 1 / ((n : ℝ) + 2)) *
                    ((((K n).prefixLateRecords (j n).castSucc (recordsK n) i hi).static
                      b).neck.scale)⁻¹) ∧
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

theorem driverResidualEstimate_of_sequenceRateEstimate {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} (h : DriverResidualEstimateWithSequenceRates F q records ε C1 C2 Ctime T₀ Qt) :
    DrvResE F q records ε C1 C2 Ctime T₀ Qt := by
  have h' := h (fun n => (n : ℝ) + 1) (fun n => 1 / ((n : ℝ) + 1)) (fun n => (n : ℝ) + 1)
    (fun n => 1 / ((n : ℝ) + 1)) (fun n => n + 2) (fun n => by positivity) (fun n => by positivity)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨qK, T₀K, recK, hdata⟩ :=
    h' A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt
  have hsep := hdata.1
  have hT₀K := hdata.2.1
  have hcanK := hdata.2.2.1
  have hacc := hdata.2.2.2.1
  have hrad := hdata.2.2.2.2.1
  have hord := hdata.2.2.2.2.2.1
  have hJ := hdata.2.2.2.2.2.2.1
  obtain ⟨r₀, w, hrw⟩ := hdata.2.2.2.2.2.2.2
  have hr0 := hrw.1
  have hw := hrw.2.1
  have hvol := hrw.2.2.1
  obtain ⟨Phi, hPhiData⟩ := hrw.2.2.2
  have hPhi := hPhiData.1
  have hcurv := hPhiData.2.1
  obtain ⟨κU, phi, hκData⟩ := hPhiData.2.2
  have hκ := hκData.1
  have hphi := hκData.2.1
  obtain ⟨Q, a₀K, hQData⟩ := hκData.2.2
  have hHI := hQData.1
  have hδ := hQData.2.1
  have hb := hQData.2.2.1
  have hbA := hQData.2.2.2.1
  have hrest := hQData.2.2.2.2
  refine ⟨qK, T₀K, recK, hsep, hT₀K, hcanK, hacc, hrad, hord, hJ, r₀, w, hr0, hw, hvol, Phi, hPhi,
    hcurv, κU, phi, hκ, hphi, Q, a₀K, hHI, hδ, fun n i hi b => ?_,
    Filter.Eventually.of_forall fun n i hi b => hbA n i hi b, hrest⟩
  simpa only [max_self] using hb n i hi b

theorem uniformDriverResidualEstimate_of_sequenceRateEstimate {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (Ctime₀ : ℝ≥0) (Cs : ℝ), 0 < Ctime₀ ∧ 1 ≤ Cs ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {q : Surgery.Topology.CutoffParameters} {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
      {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ},
      Cs ≤ C1 → Cs ≤ C2 → Ctime₀ ≤ Ctime →
      DriverResidualEstimateWithSequenceRates F q records ε C1 C2 Ctime T₀ Qt →
      DriverResidualEstimateWithUniformRates F q records ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨Ct₀, Cs, hCt₀, hCs, hall⟩ := Surgery.Topology.RetainedCoreHistory.hnotK_seq_a0.{u} hε hε'
  refine ⟨Ct₀, Cs, hCt₀, hCs, ?_⟩
  intro P g F q records C1 C2 Ctime T₀ Qt hC1 hC2 hCt h
  obtain ⟨Cb, Rn0, ζ0, δ0, m0, hCb, hRn0, hζ0, hδ0, hprod⟩ :=
    hall Ctime (θ := fun n => 1 - 1 / ((n : ℝ) + 2)) Surgery.Topology.RetainedCoreHistory.thetaCap_lt_one
  have h' := h (fun n => (Cb n)⁻¹) (fun n => min (ζ0 n) (1 / ((n : ℝ) + 1)))
    (fun n => max (Rn0 n) ((n : ℝ) + 1)) (fun n => min (δ0 n) (1 / ((n : ℝ) + 1)))
    (fun n => max (m0 n) (n + 2)) (fun n => lt_min (hζ0 n) (by positivity))
    (fun n => lt_min (hδ0 n) (by positivity)) (fun n => min_le_right _ _)
    (fun n => min_le_right _ _) (fun n => le_max_right _ _) (fun n => le_max_right _ _)
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨qK, T₀K, recK, hdata⟩ :=
    h' A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt
  have hsep := hdata.1
  have hT₀K := hdata.2.1
  have hcanK := hdata.2.2.1
  have hacc := hdata.2.2.2.1
  have hrad := hdata.2.2.2.2.1
  have hord := hdata.2.2.2.2.2.1
  have hJ := hdata.2.2.2.2.2.2.1
  obtain ⟨r₀, w, hrw⟩ := hdata.2.2.2.2.2.2.2
  have hr0 := hrw.1
  have hw := hrw.2.1
  have hvol := hrw.2.2.1
  obtain ⟨Phi, hPhiData⟩ := hrw.2.2.2
  have hPhi := hPhiData.1
  have hcurv := hPhiData.2.1
  obtain ⟨κU, phi, hκData⟩ := hPhiData.2.2
  have hκ := hκData.1
  have hphi := hκData.2.1
  obtain ⟨Q, a₀K, hQData⟩ := hκData.2.2
  have hHI := hQData.1
  have hδ := hQData.2.1
  have hb := hQData.2.2.1
  have hbA := hQData.2.2.2.1
  have hPhiA := hQData.2.2.2.2.1
  have hslab := hQData.2.2.2.2.2.1
  have hrest2 := hQData.2.2.2.2.2.2
  have hQp : ∀ n : ℕ, 0 < max ((n : ℝ) + 1) (Q n) := fun n =>
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hslab' : ∀ n : ℕ, (K n).EventSlabsDerivative Ctime (max ((n : ℝ) + 1) (Q n))
      (Fin.last (K n).eventCount) := fun n =>
    DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.eventSlabsDerivative_threshold_mono (hslab n) (le_max_right _ _)
  refine ⟨qK, T₀K, recK, hsep, hT₀K, hcanK, fun n => (hacc n).trans (min_le_right _ _),
    fun n => (le_max_right _ _).trans (hrad n), fun n => (le_max_right _ _).trans (hord n), hJ, r₀,
    w, hr0, hw, hvol, Phi, hPhi, hcurv, κU, phi, hκ, hphi, Q, a₀K, ?_, hHI,
    fun n i hi => (hδ n i hi).trans (min_le_right _ _),
    fun n i hi b => ((mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_of_lt (hQp n))).trans (hb n i hi b)),
    Filter.Eventually.of_forall fun n i hi b => hbA n i hi b, hPhiA, hslab, hrest2⟩
  intro j hjt htj yG hyG
  refine Surgery.Topology.RetainedCoreHistory.hnot_prefix_of_hnotK (t := fun n => (σ n : ℝ))
    (θ := fun n => 1 - 1 / ((n : ℝ) + 2)) (D := fun n => (n : ℝ) + 1) j recK yG (fun _ => le_rfl)
    (fun _ => le_rfl) ?_
  exact hprod (K := K) hC1 hC2 hCt σ hjt htj (Q := fun n => max ((n : ℝ) + 1) (Q n)) (T₀ := T₀K)
    (p := qK) (pF := fun n => q.rescale (c n) (hc n)) (recordsK := recK)
    (fun n i => (records (ind n) i).rescale (c n) (hc n)) (a₀ := a₀K) hHI hcanK
    (fun n i hi => (hδ n i hi).trans (min_le_left _ _))
    (fun n => (hacc n).trans (min_le_left _ _)) (fun n => (le_max_left _ _).trans (hrad n))
    (fun n => (le_max_left _ _).trans (hord n)) hQp
    (fun n => ((K n).prefixDt_of_lastDt (j n) (hslab' n) le_rfl).1)
    (fun n => ((K n).prefixDt_of_lastDt (j n) (hslab' n) (htj n).le).2)
    (fun n i hi b _ _ => by
      have h1 := hb n i hi b
      have h2 : (Cb n)⁻¹ * max ((n : ℝ) + 1) (Q n) ≤ ((recK n i hi).static b).neck.scale :=
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (hQp n))).trans h1)
      exact (inv_mul_le_iff₀ (hCb n)).mp h2)
    (fun n i hi b _ _ => hbA n i hi b) y hyG hsel

end DifferentialGeometry.RicciFlow.LongTime

end

end


set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def retainedEventWindowDriverResidualUniformTimeBound (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} h.1 h.2)
  else 1

def retainedEventWindowDriverResidualUniformCoefficientBound (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} h.1 h.2))
  else 1

theorem one_le_retainedEventWindowDriverResidualUniformCoefficientBound (ε : ℝ) : 1 ≤ retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold retainedEventWindowDriverResidualUniformCoefficientBound
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} h.1 h.2))).2.1
  · unfold retainedEventWindowDriverResidualUniformCoefficientBound
    rw [dite_eq_right h]

def driverResidualUniformTimeBound (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} h.1 h.2)
  else 1

def driverResidualUniformCoefficientBound (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} h.1 h.2))
  else 1

theorem one_le_driverResidualUniformCoefficientBound (ε : ℝ) : 1 ≤ driverResidualUniformCoefficientBound.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold driverResidualUniformCoefficientBound
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} h.1 h.2))).2.1
  · unfold driverResidualUniformCoefficientBound
    rw [dite_eq_right h]

def ctSeq (ε : ℝ) : ℝ≥0 :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (RetainedCoreHistory.hnotK_seq_a0.{u} h.1 h.2)
  else 1

def csSeq (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 / 11 then
    Classical.choose (Classical.choose_spec (RetainedCoreHistory.hnotK_seq_a0.{u} h.1 h.2))
  else 1

theorem one_le_csSeq (ε : ℝ) : 1 ≤ csSeq.{u} ε := by
  by_cases h : 0 < ε ∧ ε < 1 / 11
  · unfold csSeq
    rw [dite_eq_left h]
    exact (Classical.choose_spec
      (Classical.choose_spec (RetainedCoreHistory.hnotK_seq_a0.{u} h.1 h.2))).2.1
  · unfold csSeq
    rw [dite_eq_right h]

def jointDriverResidualUniformCoefficientBound (ε : ℝ) : ℝ := max (max (retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε) (driverResidualUniformCoefficientBound.{u} ε)) (csSeq.{u} ε)

def jointDriverResidualUniformTimeBound (ε : ℝ) : ℝ≥0 := max (max (retainedEventWindowDriverResidualUniformTimeBound.{u} ε) (driverResidualUniformTimeBound.{u} ε)) (ctSeq.{u} ε)

theorem one_le_jointDriverResidualUniformCoefficientBound (ε : ℝ) : 1 ≤ jointDriverResidualUniformCoefficientBound.{u} ε :=
  (one_le_retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem retainedEventWindowDriverResidualUniformCoefficientBound_le_joint_bound (ε : ℝ) : retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε ≤ jointDriverResidualUniformCoefficientBound.{u} ε :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem driverResidualUniformCoefficientBound_le_joint_bound (ε : ℝ) : driverResidualUniformCoefficientBound.{u} ε ≤ jointDriverResidualUniformCoefficientBound.{u} ε :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound (ε : ℝ) : csSeq.{u} ε ≤ jointDriverResidualUniformCoefficientBound.{u} ε := le_max_right _ _

theorem retainedEventWindowDriverResidualUniformTimeBound_le_joint_bound (ε : ℝ) : retainedEventWindowDriverResidualUniformTimeBound.{u} ε ≤ jointDriverResidualUniformTimeBound.{u} ε :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem driverResidualUniformTimeBound_le_joint_bound (ε : ℝ) : driverResidualUniformTimeBound.{u} ε ≤ jointDriverResidualUniformTimeBound.{u} ε :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem sequenceRateDriverResidualUniformTimeBound_le_joint_bound (ε : ℝ) : ctSeq.{u} ε ≤ jointDriverResidualUniformTimeBound.{u} ε := le_max_right _ _

theorem uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate_and_joint_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h1 : jointDriverResidualUniformCoefficientBound.{u} ε ≤ C1) (h2 : jointDriverResidualUniformCoefficientBound.{u} ε ≤ C2) (h3 : jointDriverResidualUniformTimeBound.{u} ε ≤ Ctime)
    (h : DriverResidualEstimateWithRetainedEventWindowWithSequenceRates F q records ε C1 C2 Ctime T₀ Qt) :
    DriverResidualEstimateWithRetainedEventWindowWithUniformRates F q records ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨-, -, hs⟩ := Classical.choose_spec (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε'))
  have k1 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) ≤ C1 := by
    have e : retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold retainedEventWindowDriverResidualUniformCoefficientBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (retainedEventWindowDriverResidualUniformCoefficientBound_le_joint_bound.{u} ε).trans h1
  have k2 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) ≤ C2 := by
    have e : retainedEventWindowDriverResidualUniformCoefficientBound.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold retainedEventWindowDriverResidualUniformCoefficientBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (retainedEventWindowDriverResidualUniformCoefficientBound_le_joint_bound.{u} ε).trans h2
  have k3 : Classical.choose (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε') ≤ Ctime := by
    have e : retainedEventWindowDriverResidualUniformTimeBound.{u} ε = Classical.choose (uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate.{u} hε hε') := by
      unfold retainedEventWindowDriverResidualUniformTimeBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (retainedEventWindowDriverResidualUniformTimeBound_le_joint_bound.{u} ε).trans h3
  exact hs k1 k2 k3 h

theorem uniformDriverResidualEstimate_of_sequenceRateEstimate_and_joint_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h1 : jointDriverResidualUniformCoefficientBound.{u} ε ≤ C1) (h2 : jointDriverResidualUniformCoefficientBound.{u} ε ≤ C2) (h3 : jointDriverResidualUniformTimeBound.{u} ε ≤ Ctime)
    (h : DriverResidualEstimateWithSequenceRates F q records ε C1 C2 Ctime T₀ Qt) :
    DriverResidualEstimateWithUniformRates F q records ε C1 C2 Ctime T₀ Qt := by
  obtain ⟨-, -, hs⟩ := Classical.choose_spec (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε'))
  have k1 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) ≤ C1 := by
    have e : driverResidualUniformCoefficientBound.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold driverResidualUniformCoefficientBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (driverResidualUniformCoefficientBound_le_joint_bound.{u} ε).trans h1
  have k2 : Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) ≤ C2 := by
    have e : driverResidualUniformCoefficientBound.{u} ε =
        Classical.choose (Classical.choose_spec (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε')) := by
      unfold driverResidualUniformCoefficientBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (driverResidualUniformCoefficientBound_le_joint_bound.{u} ε).trans h2
  have k3 : Classical.choose (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε') ≤ Ctime := by
    have e : driverResidualUniformTimeBound.{u} ε = Classical.choose (uniformDriverResidualEstimate_of_sequenceRateEstimate.{u} hε hε') := by
      unfold driverResidualUniformTimeBound; rw [dite_eq_left ⟨hε, hε'⟩]
    rw [← e]; exact (driverResidualUniformTimeBound_le_joint_bound.{u} ε).trans h3
  exact hs k1 k2 k3 h

end DifferentialGeometry.RicciFlow.LongTime
