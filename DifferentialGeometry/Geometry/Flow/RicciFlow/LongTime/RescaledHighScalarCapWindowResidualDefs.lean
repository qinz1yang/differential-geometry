module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeparationWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualAtHorizon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstExitTwinScaleSeparation

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def rescaledHighScalarCapWindowResidual (K : ℕ → RetainedCoreHistory.{u}) (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (yK : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier) (R : ℕ → ℝ)
    (qK : ℕ → CutoffParameters) (T₀K : ℕ → ℝ) : Prop :=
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
  let qX : ℕ → CutoffParameters := qK
  let T₀X : ℕ → ℝ := T₀K
  ∀ (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier), (∀ n, HEq (ys n) (y n)) →
    ∃ (Ctime : ℝ≥0),
    ∃ (phi : ℝ → ℝ),
    ∃ (_ : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi),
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
    ∃ (_ : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (pT n) r),
    ∃ (_ : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2),
    ∃ (a₀X : ℕ → ℝ),
    ∃ (_ : ∀ n, 0 ≤ a₀X n),
    ∃ (_ : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
        InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀X n + τ) x),
    ∃ (_ : ∀ n, 1 ≤ R n * aSeed n),
    ∃ (_ : ∀ n, T₀X n ≤ aSeed n),
    ∃ (_ : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
        ((Hs n).event e).old = ((Hs n).event e).transition.trace.retainedCore),
    ∃ (_ : ∀ n, StandardCap.transitionEnd + 10 < (qX n).modelRadius),
    ∃ (_ : ∀ n, riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
          ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
            ((Hs n).activeStage_mono (hsT n))) (ys n) ≠ ⊤),
    True

end DifferentialGeometry.RicciFlow.Surgery.Topology
