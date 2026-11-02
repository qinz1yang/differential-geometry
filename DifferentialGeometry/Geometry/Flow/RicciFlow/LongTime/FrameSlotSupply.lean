import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeDerivativeRetainedEventWindowDriverResidualUniformRates
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThresholdSeedDriverResidualSupply
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CenterScalarControl
import DifferentialGeometry.Geometry.Neck.PinchingDatum
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Analysis.Asymptotics.EventuallyDominates

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def R4HnotC {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) : Prop :=
  ∃ (Nf ζ Rn δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ), (∀ n, 0 < Nf n) ∧ (∀ n, 0 < ζ n) ∧ (∀ n, 0 < δ₀ n) ∧
  ∀ (Aseed : ℝ),
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, 2 < (Tn k : ℝ)) →
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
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
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
          (∀ k, riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
              ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                ((Kh k).activeStage_mono (hsT k))) (y k) +
            ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((Aseed + 3) * 1)) →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ (pm : ∀ k, ((Kh k).stage (i k).castSucc).Carrier)
          (t : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y' : ∀ k, ((Kh k).stageAt (t k)).Carrier)
          (hat : ∀ k, aSeed k ≤ t k) (hts : ∀ k, t k ≤ σ k),
          (∀ k, HEq (y' k) (pm k)) →
          (∀ k, ∃ wp : ((Kh k).stage (i k).succ).Carrier, HEq (y k) wp ∧
            ((Kh k).event (i k)).RegularCrossing (pm k) wp) →
          (∀ k, (Kh k).time (i k).castSucc < (t k : ℝ) ∧ (t k : ℝ) < (Kh k).time (i k).succ) →
          (∀ k, (σ k : ℝ) - t k ≤ 1 / R k) →
          (∀ k, riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k))
              ((seedTrace k).point ((Kh k).activeStage (t k)) ((Kh k).activeStage_mono (hat k))
                ((Kh k).activeStage_mono ((hts k).trans (hsT k)))) (y' k) ≤
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                  ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal (1 / Real.sqrt (R k))) →
          (∀ k, metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k)) (y' k) <
            2 * R k) →
          (∀ k, R k / 2 <
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k)) (y' k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvt : v ≤ t k),
            (t k : ℝ) - (L k - 2) ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvt.trans ((hts k).trans (hsT k))))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k))
                    ((seedTrace k).point ((Kh k).activeStage (t k))
                      ((Kh k).activeStage_mono (hat k))
                      ((Kh k).activeStage_mono ((hts k).trans (hsT k)))) (y' k) +
                  ENNReal.ofReal ((L k - 2) / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
      ∀ (Q : ℕ → ℝ), (∀ k, R k ≤ Q k) →
      let K : ℕ → RetainedCoreHistory.{u} := fun k =>
        (F.tower.history (ind k)).rescale (c k) (hc k)
      ∀ (qK : ℕ → CutoffParameters) (T₀K : ℕ → ℝ)
        (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
          GeometricCutoffRecord (K n).toHistory i (qK n))
        (pF : ℕ → CutoffParameters) (a₀K : ℕ → ℝ),
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n : ℕ, (qK n).modelAccuracy ≤ ζ n) → (∀ n : ℕ, Rn n ≤ (qK n).modelRadius) →
      (∀ n : ℕ, m₀ n ≤ (qK n).modelOrder) →
      (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀K n) x ∧
        -3 / a₀K n ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ (n : ℕ) i hi b, Nf n * Q n ≤ ((recordsK n i hi).static b).neck.scale) →
      (∀ (n : ℕ) i hi b, 1 ≤ a₀K n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n (i : Fin (K n).eventCount),
        ((K n).toHistory.event i).incoming.DerivativeBoundBefore Ctime (Q n)
          (min ((K n).time i.succ) (Tn n : ℝ))) →
      (∀ n, T₀K n ≤ (aSeed n : ℝ)) →
      pointwiseCapWindowAvoidanceResidual K t y' qK T₀K recordsK

def R4Slot {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : CutoffParameters) (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (Θ' : ℕ → ℝ) : Prop :=
  ∀ (Aseed : ℝ),
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, 2 < (Tn k : ℝ)) →
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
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
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
          (∀ k, riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
              ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                ((Kh k).activeStage_mono (hsT k))) (y k) +
            ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((Aseed + 3) * 1)) →
          (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ (pm : ∀ k, ((Kh k).stage (i k).castSucc).Carrier)
          (t : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y' : ∀ k, ((Kh k).stageAt (t k)).Carrier)
          (hat : ∀ k, aSeed k ≤ t k) (hts : ∀ k, t k ≤ σ k),
          (∀ k, HEq (y' k) (pm k)) →
          (∀ k, ∃ wp : ((Kh k).stage (i k).succ).Carrier, HEq (y k) wp ∧
            ((Kh k).event (i k)).RegularCrossing (pm k) wp) →
          (∀ k, (Kh k).time (i k).castSucc < (t k : ℝ) ∧ (t k : ℝ) < (Kh k).time (i k).succ) →
          (∀ k, (σ k : ℝ) - t k ≤ 1 / R k) →
          (∀ k, riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k))
              ((seedTrace k).point ((Kh k).activeStage (t k)) ((Kh k).activeStage_mono (hat k))
                ((Kh k).activeStage_mono ((hts k).trans (hsT k)))) (y' k) ≤
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                  ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal (1 / Real.sqrt (R k))) →
          (∀ k, metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k)) (y' k) <
            2 * R k) →
          (∀ k, R k / 2 <
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k)) (y' k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvt : v ≤ t k),
            (t k : ℝ) - (L k - 2) ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvt.trans ((hts k).trans (hsT k))))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (t k)) (t k))
                    ((seedTrace k).point ((Kh k).activeStage (t k))
                      ((Kh k).activeStage_mono (hat k))
                      ((Kh k).activeStage_mono ((hts k).trans (hsT k)))) (y' k) +
                  ENNReal.ofReal ((L k - 2) / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
      (∀ k, Θ' k ≤ c k * (Tn k : ℝ)) →
      depthExtensionBlock (fun k => (F.tower.history (ind k)).rescale (c k) (hc k)) t y'
        (centerScalar (fun k => (F.tower.history (ind k)).rescale (c k) (hc k)) t y')

theorem ne_top_of_compR {a b c d e : ℝ≥0∞} (hc : c ≠ ⊤) (he : e ≠ ⊤) (h1 : a ≤ b + c)
    (h2 : b + d ≤ e) : a ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(ENNReal.add_ne_top.1 (ne_top_of_le_ne_top he h2)).1, hc⟩) h1

theorem sepBound {R : ℕ → ℝ} (hR : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ, ((n : ℝ) + 1) * R n ≤ s →
      2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) < s := by
  have hR1 : ∀ᶠ n in atTop, 1 ≤ R n := by
    filter_upwards with n
    linarith [hR n, Nat.cast_nonneg (α := ℝ) n]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * R n) atTop atTop := by
    refine tendsto_atTop_mono' atTop (Eventually.of_forall fun n => ?_)
      tendsto_natCast_atTop_atTop
    have hn1 : (1 : ℝ) ≤ R n := by
      linarith [hR n, Nat.cast_nonneg (α := ℝ) n]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * R n := mul_le_mul_of_nonneg_left hn1 hn0
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (DifferentialGeometry.Analysis.eventually_two_mul_max_lt_of_tendsto_nat_mul
      (A := 3 / ((1 : ℝ) / 100) ^ 2) (C := C) hR1 hlim (by positivity) hC)
  exact ⟨N, fun n hn s hs => hN n hn s hs⟩

theorem exists_cutoffSlot_of_engine {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε C1 C2 : ℝ} {Ctime : ℝ≥0} (hC2 : 0 ≤ C2)
    (q : CutoffParameters) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hδq : Tendsto q.delta atTop (𝓝 0))
    (recQ : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrecent : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply recQ)
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((recQ n i).static b).neck.scale)
    (hTD : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    {phi : ℝ → ℝ} (hphi : Perelman.AdmissiblePinchingFunction phi)
    (hpinK : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ)
      (i' : Fin ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.eventCount),
      Perelman.PhiAlmostNonnegative
        (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.event i').incoming.flow
        (Ico (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.time i'.castSucc)
          (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory.time i'.succ) ∩
          Ici (1 / 2)) phi)
    (hnotC : R4HnotC F ε C1 C2 Ctime) :
    ∃ Θ' : ℕ → ℝ, R4Slot F q ε C1 C2 Ctime Θ' := by
  obtain ⟨Nf, ζ, Rn, δ₀, m₀, hNf, hζ, hδ₀, hnot⟩ := hnotC
  obtain ⟨a₀, ha₀, hHI⟩ := exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
  obtain ⟨Θ, hΘ⟩ := exists_cutoff_records_of_seed_threshold recQ hrecent hanti hδq hfine ha₀ hHI
    Nf (fun n => min (ζ n) (1 / ((n : ℝ) + 1))) (fun n => max (Rn n) ((n : ℝ) + 1))
    (fun n => min (δ₀ n) (1 / ((n : ℝ) + 1))) (fun n => max (m₀ n) (n + 2))
    (fun n => lt_min (hζ n) (by positivity)) (fun n => lt_min (hδ₀ n) (by positivity))
  refine ⟨fun k => 2 * Θ k, ?_⟩
  intro Aseed ind c hc Kh Tn pT hTc aSeed haT hclock hone hsm hTn2 seedTrace σ y R hsT has L hRdef
    hRpos hRr hL hsel hgood haS hTnS hroom hradii hgateP hceil i hi pm t y' hat hts hy' hcross
    hslab hclose hcompR hcmp hcmpL hgood' hΘ'
  have hTnc : ∀ n, 0 ≤ c n * (Tn n : ℝ) := fun n => mul_nonneg (hc n).le (Tn n).2.1
  have h2c : ∀ n, 2 * c n < c n * (Tn n : ℝ) := fun n => by
    have := hTn2 n
    nlinarith [hc n]
  have hΘc : ∀ n, Θ n ≤ c n * (aSeed n : ℝ) := fun n => by
    have h1 := hΘ' n
    have h2 := hTn2 n
    have h3 := hclock n
    nlinarith [hc n, mul_pos (hc n) (sub_pos.2 h2)]
  have hRρ : ∀ n, R n ≤ c n * (q.neckRadius (c n * (Tn n : ℝ)) ^ 2)⁻¹ := fun n => by
    have := hceil n
    rwa [RetainedCoreHistory.neckRadius_rescale_inv_sq (hc n) q (Tn n)] at this
  have hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      (aSeed n : ℝ) ≤ ((Tn n : ℝ) - 1 ^ 2 / 2 + L n ^ 2 / R n) - T / R n := by
    intro T hT
    filter_upwards [hL.eventually_ge_atTop (max T 1)] with n hn
    have hLT : T ≤ L n := (le_max_left _ _).trans hn
    have hL1 : 1 ≤ L n := (le_max_right _ _).trans hn
    have hLL : T ≤ L n ^ 2 := by nlinarith
    have hnn : 0 ≤ (L n ^ 2 - T) / R n := div_nonneg (by linarith) (hRpos n).le
    have : L n ^ 2 / R n - T / R n = (L n ^ 2 - T) / R n := by ring
    have h3 := hclock n
    linarith
  obtain ⟨p, recKHo, hacc, hrad, hord, hcan, hδ, hbirth, hbirthA, hHIk, -, -⟩ :=
    hΘ (fun n => c n * (aSeed n : ℝ)) hΘc ind c (fun n => (Tn n : ℝ) - 1 ^ 2 / 2 + L n ^ 2 / R n)
      L R (fun n => (Tn n : ℝ)) (fun n => c n * (Tn n : ℝ)) (fun n => (aSeed n : ℝ)) hc
      (fun n => rfl) hTnc h2c hclock hone (fun n => le_rfl) (fun n => le_of_eq (by ring)) hRr hRρ
      hwin
  have hT0eq : ∀ n, max 1 (c n * (aSeed n : ℝ) / c n) = (aSeed n : ℝ) := fun n =>
    t0K_eq_aSeed (hc n) (hone n)
  have hcanK : ∀ n i hi b, (((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n)
      i hi).static b).hasCanonicalWindow := fun n =>
    (F.tower.history (ind n)).hcanK_rescale (hc n) (recKHo n) (hcan n)
  have hQpos : ∀ n, 0 < ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ := fun n =>
    lt_of_lt_of_le (hRpos n) (hceil n)
  have hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) *
      max ((n : ℝ) + 1) (((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹) ≤
      (((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi).static b
        ).neck.scale := fun n i hi b =>
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_trans (by positivity) (le_max_left _ _))) (hbirth n i hi b)
  have hNfQ : ∀ (n : ℕ) i hi b, Nf n *
      ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ ≤
      (((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi).static b
        ).neck.scale := fun n i hi b =>
    le_trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (hQpos n).le
      (le_trans (by positivity) (le_max_left _ _))) (hbirth n i hi b)
  have hslabT : ∀ n (i : Fin ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount),
      ((((F.tower.history (ind n)).rescale (c n) (hc n)).toHistory.event i).incoming
        ).DerivativeBoundBefore Ctime
        (((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹)
        (min (((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ) (Tn n : ℝ)) :=
    fun n i => hslabK_of_tds hanti hTD ind c hc (fun n => (Tn n : ℝ)) n i
  have haccN : ∀ n : ℕ, ((p n).rescale (c n) (hc n)).modelAccuracy ≤ 1 / ((n : ℝ) + 1) :=
    fun n => (hacc n).trans (min_le_right _ _)
  have hradN : ∀ n : ℕ, (n : ℝ) + 1 ≤ ((p n).rescale (c n) (hc n)).modelRadius :=
    fun n => (le_max_right _ _).trans (hrad n)
  have hordN : ∀ n : ℕ, n + 2 ≤ ((p n).rescale (c n) (hc n)).modelOrder :=
    fun n => (le_max_right _ _).trans (hord n)
  have h3 := hnot Aseed ind c hc Tn pT hTc aSeed haT hclock hone hsm hTn2 seedTrace σ y R hsT has
    L hRdef hRpos hRr hL hsel hgood haS hTnS hroom hradii hgateP i hi pm t y' hat hts hy' hcross
    hslab hclose hcompR hcmp hcmpL hgood'
    (fun n => ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹) hceil
    (fun n => (p n).rescale (c n) (hc n)) (fun n => max 1 (c n * (aSeed n : ℝ) / c n))
    (fun n i hi => (F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi)
    (fun n => q.rescale (c n) (hc n)) (fun n => a₀ / c n) hcanK
    (fun n => (hacc n).trans (min_le_left _ _)) (fun n => (le_max_left _ _).trans (hrad n))
    (fun n => (le_max_left _ _).trans (hord n))
    hHIk (fun n i hi => (hδ n i hi).trans (min_le_left _ _)) hNfQ hbirthA hslabT
    (fun n => (hT0eq n).le)
  have hfinK : ∀ n, riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (t n)) (t n))
      ((seedTrace n).point ((Kh n).activeStage (t n)) ((Kh n).activeStage_mono (hat n))
        ((Kh n).activeStage_mono ((hts n).trans (hsT n)))) (y' n) ≠ ⊤ := fun n =>
    ne_top_of_compR ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hcompR n) (hgateP n)
  have hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (j : Fin ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount)
        (hj : max 1 (c n * (aSeed n : ℝ) / c n) ≤
          ((F.tower.history (ind n)).rescale (c n) (hc n)).time j.succ) b,
        (σ n : ℝ) - T / R n < ((F.tower.history (ind n)).rescale (c n) (hc n)).time j.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) <
          (((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) j hj).static b
            ).neck.scale := by
    intro T _ C hC
    obtain ⟨N, hN⟩ := sepBound hRr C hC
    filter_upwards [eventually_ge_atTop N] with n hn j hj b _
    refine hN n hn _ ?_
    have h1 := hscaleK n j hj b
    have h2 : R n ≤ max ((n : ℝ) + 1) (((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹) :=
      (hceil n).trans (le_max_right _ _)
    exact le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
  have hT₀K : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      max 1 (c n * (aSeed n : ℝ) / c n) ≤ (σ n : ℝ) - T / R n := by
    intro T hT
    filter_upwards [haS T hT] with n hn
    rw [hT0eq n]
    exact hn
  have hT₀X : ∀ᶠ n in atTop,
      max 1 (c n * (aSeed n : ℝ) / c n) ≤ (t n : ℝ) - (1 / 100 : ℝ) ^ 2 := by
    filter_upwards [hTnS 1 one_pos] with n hn
    rw [hT0eq n]
    have h1 := hclose n
    have h2 := hclock n
    have h3 : (1 : ℝ) / R n = 1 / R n := rfl
    nlinarith [h1, h2, hn]
  exact traced_region_and_depth_extendable_of_center_scalar (K := fun n => (F.tower.history (ind n)).rescale (c n) (hc n))
    (Ctime := Ctime) (ε := ε) (C1 := C1) (C2 := C2) hC2
    (qK := fun n => (p n).rescale (c n) (hc n))
    (T₀K := fun n => max 1 (c n * (aSeed n : ℝ) / c n))
    (recordsK := fun n i hi =>
      (F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi)
    hcanK haccN hradN hordN (pF := fun n => q.rescale (c n) (hc n))
    (fun n i => (recQ (ind n) i).rescale (c n) (hc n))
    (fun n i hi => (hδ n i hi).trans (min_le_right _ _)) hphi
    (Q := fun n => ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹)
    (a₀K := fun n => a₀ / c n) hHIk hscaleK (Filter.Eventually.of_forall hbirthA)
    (fun n i t ht x => hpinK ind c hc n i t ⟨ht.1, (by norm_num : (1 / 2 : ℝ) ≤ 1).trans
      ((le_max_left _ _).trans ht.2)⟩ x)
    Tn aSeed haT pT seedTrace hslabT hclock hone hsm σ t y' hsT hat hts hRpos hRr hL i hslab hclose
    hcmp hcmpL hTnS hgood' hfinK hsep hT₀K (fun n => div_pos ha₀ (hc n)) hT₀X h3

end DifferentialGeometry.RicciFlow.Surgery.Topology
