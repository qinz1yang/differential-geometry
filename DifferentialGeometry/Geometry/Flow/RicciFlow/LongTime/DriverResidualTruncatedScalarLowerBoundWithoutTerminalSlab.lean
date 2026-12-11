module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthDriver
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthExtendableReindex
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TruncatedBodyTerminalSlabTimeControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualTruncatedScalarLowerBound

open DifferentialGeometry.RicciFlow.EventData

@[expose] public section

section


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

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_subseq_forall_depthExtendable_truncated_conditional
    {Cg : ℝ} (hCg : 4 ≤ Cg)
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (ind : ℕ → ℕ)
    (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n)
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    (hKF : K = fun n => (F.tower.history (ind n)).rescale (c n) (hc n))
    (Hs : ℕ → ObservedHistory.{u})
    (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier)
    (R : ℕ → ℝ)
    (hRn1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    {Cst : ℝ≥0}
    (hsurvive : ∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (A / Real.sqrt (R n)),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n) →
        (Hs n).isTracedRegion (ts n) (ys n) (A / Real.sqrt (R n)) (T / R n) (K * R n))
    (hanchor0 : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (A / Real.sqrt (R n)),
        metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n)
    (hextend : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
      (∀ T : ℝ, 0 < T → T < Tstar → ObservedHistory.DepthExtendable Hs ts ys R σ T) →
      (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((Hs (σ i)).stageMetric
          ((Hs (σ i)).activeStage (ts (σ i))) (ts (σ i))) (ys (σ i))
          (A / Real.sqrt (R (σ i))),
      ∀ (w : Icc (0 : ℝ) (Hs (σ i)).horizon),
        (w : ℝ) = ts (σ i) - T' / R (σ i) →
      ∀ (hwt : w ≤ ts (σ i))
        (Bt : Surgery.Topology.BackwardPointTrace (Hs (σ i)) ((Hs (σ i)).activeStage w)
          ((Hs (σ i)).activeStage (ts (σ i)))
          ((Hs (σ i)).activeStage_mono hwt) x),
        metricScalarAt ((Hs (σ i)).stageMetric ((Hs (σ i)).activeStage w) w)
          (Bt.point ((Hs (σ i)).activeStage w) le_rfl
            ((Hs (σ i)).activeStage_mono hwt)) ≤
          M * R (σ i)) →
      ObservedHistory.DepthExtendable Hs ts ys R σ (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1))))
    {r₀ w : ℝ}
    (hr₀ : 0 < r₀)
    (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
            ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
            (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (r₀ / Real.sqrt (R n))))
    {κ : ℝ}
    (hκ : 0 < κ)
    (ρnc : ℕ → ℝ)
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hkappaC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T K : ℝ, 0 < D → 0 < T → 0 ≤ K →
        (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * D / Real.sqrt (R n))
          (T / R n) (K * R n)) → ∀ᶠ n in map φ atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Hs n).isParabolicallyRmControlledBall v
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'')
    {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          curvatureOperatorLowerBoundAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
            (metricAlgebraicCurvatureTensorAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
            (Phi (metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))))
    {ε : ℝ}
    (hε : 0 < ε)
    (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u})
    (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    {C1' C2' : ℝ}
    {Ctime' : ℝ≥0}
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, ts n ≤ Tn n)
    (has : ∀ n, aSeed n ≤ ts n)
    (p : ∀ n, ((Hs n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (Tn n)) ((Hs n).activeStage_mono (haT n)) (p n))
    (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ ts n),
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
        (Hs n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ ts n - T / R n)
    (hKh : Hs = fun n => (K n).toHistory)
    (r : ℕ → ℝ)
    (hhalf : ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (ts n : ℝ))
    (htime : ∀ᶠ n in atTop, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ᶠ n in atTop, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (p n) (r n))
    (hclock : ∀ᶠ n in atTop, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    {pF : Surgery.Topology.CutoffParameters}
    (records : ∀ n (e : Fin (F.tower.history n).eventCount),
      Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory e pF)
    (q : ℕ → Surgery.Topology.CutoffParameters)
    (T₀ : ℕ → ℝ)
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (q n))
    (hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        (ts n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale)
    (hT₀ : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀ n ≤ (ts n : ℝ) - T / R n)
    (hεle : ε ≤ Surgery.Topology.coneAccuracy)
    {κU : ℝ}
    (hκU : 0 < κU)
    {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {Q : ℕ → ℝ}
    {G : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon →
      ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n h, G n h = ((K n).finalSlab h).restrictIncoming le_rfl h le_rfl)
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x)
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (pF.rescale (c n) (hc n)).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1))
    (hacc : ∀ n : ℕ, (q n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (q n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (q n).modelOrder)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b,
      1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (hslabK : ∀ n (j₀ : Fin (K n).eventCount),
      ((K n).toHistory.event j₀).incoming.DerivativeBoundBefore Ctime' (Q n)
        (min ((K n).time j₀.succ) (Tn n : ℝ)))
    (hpinchF : ∀ n h, Perelman.PhiAlmostNonnegative (G n h).flow
      (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi)
    (hderF : ∀ n h, (G n h).DerivativeBoundBefore Ctime' (Q n) (min (K n).horizon (Tn n : ℝ)))
    (ρV : ℕ → ℝ)
    (hρV : Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop)
    (hC2 : 0 ≤ C2')
    {Aκ : ℝ}
    (hroom : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ ts n - L n ^ 2 / R n)
    (hdistσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
          ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
            ((Hs n).activeStage_mono (hsT n))) (ys n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r n))
    (hκR : ∀ᶠ n in atTop, ∀ (j : Fin (Hs n).eventCount) (c : ((Hs n).stage j.castSucc).Carrier)
      (U : Set ((Hs n).stage j.castSucc).Carrier) (a t ρU : ℝ),
      (Tn n : ℝ) - r n ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time j.castSucc < τ → (τ : ℝ) < (Hs n).time j.succ →
        ∀ z ∈ U, ∀ zz cc : ((Hs n).stageAt τ).Carrier, HEq zz z → HEq cc c →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ) cc zz <
            ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time j.castSucc < τ → (τ : ℝ) < (Hs n).time j.succ →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Hs n).stageAt τ).Carrier, HEq cc c →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ)
              ((seedTrace n).point ((Hs n).activeStage τ) ((Hs n).activeStage_mono hav)
                ((Hs n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
            ENNReal.ofReal (Aκ * r n)) →
      ∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time j.castSucc < τ → (τ : ℝ) < (Hs n).time j.succ →
        ∀ z ∈ U, ∀ zz : ((Hs n).stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ ρV n → (Hs n).isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κU * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt τ).Carrier
              ((Hs n).stageMetric ((Hs n).activeStage τ) τ)
              (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ) zz b))
    (hκRF : ∀ᶠ n in atTop, ∀ (c : ((Hs n).stage (Fin.last (Hs n).eventCount)).Carrier)
      (U : Set ((Hs n).stage (Fin.last (Hs n).eventCount)).Carrier) (a t ρU : ℝ),
      (Tn n : ℝ) - r n ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time (Fin.last (Hs n).eventCount) < τ → (τ : ℝ) < (Hs n).horizon →
        ∀ z ∈ U, ∀ zz cc : ((Hs n).stageAt τ).Carrier, HEq zz z → HEq cc c →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ) cc zz <
            ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time (Fin.last (Hs n).eventCount) < τ → (τ : ℝ) < (Hs n).horizon →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Hs n).stageAt τ).Carrier, HEq cc c →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ)
              ((seedTrace n).point ((Hs n).activeStage τ) ((Hs n).activeStage_mono hav)
                ((Hs n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
            ENNReal.ofReal (Aκ * r n)) →
      ∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time (Fin.last (Hs n).eventCount) < τ → (τ : ℝ) < (Hs n).horizon →
        ∀ z ∈ U, ∀ zz : ((Hs n).stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ ρV n → (Hs n).isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κU * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt τ).Carrier
              ((Hs n).stageMetric ((Hs n).activeStage τ) τ)
              (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ) zz b))
    {rX : ℝ}
    (hrX : 0 < rX)
    (hsmallX : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (p n) rX)
    (hclockX : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - rX ^ 2)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (T₀X : ℕ → ℝ)
    (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (hOldX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      ((Hs n).event e).old = ((Hs n).event e).transition.trace.retainedCore) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ T : ℝ, 0 < T → ObservedHistory.DepthExtendable Hs ts ys R σ T := by
  subst hKF
  subst hKh
  have hR : ∀ n, 0 < R n := fun n => lt_of_lt_of_le (by positivity) (hRn1 n)
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_mono hRn1 (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hordE : ∀ᶠ n in atTop, 2 ≤ (q n).modelOrder :=
    Filter.Eventually.of_forall fun n => le_trans (Nat.le_add_left 2 n) (hord n)
  have hradE : ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius := by
    obtain ⟨N, hN⟩ := exists_nat_gt (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hrad n]
  have hacc_ev : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ n in atTop, (q n).modelAccuracy ≤ ε₀ := by
    intro ε₀ hε₀
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε₀
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hNn
    linarith [hacc n]
  have hT₀' : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (ts n : ℝ) - B / R n := by
    intro B
    filter_upwards [hT₀ (max B 1) (lt_of_lt_of_le one_pos (le_max_right B 1))] with n hn
    have hBR : B / R n ≤ max B 1 / R n := div_le_div_of_nonneg_right (le_max_left B 1) (hR n).le
    linarith
  obtain ⟨ε₁, hε₁, hQC⟩ := distance_control_eventually_any_position.{u}
  have hdistQC := hQC (fun n => (F.tower.history (ind n)).rescale (c n) (hc n)) ts ys R r
    (fun n => L n / 4) Tn aSeed haT hsT has p seedTrace hhalf htime
    (Filter.Eventually.of_forall hR) (Filter.Tendsto.atTop_div_const (by norm_num) hL) hsmall
    hclock hRr le_rfl
    (Filter.Eventually.of_forall fun n => ObservedHistory.hpin_rescaled_of_records F records ind c hc n) q T₀
    recordsK (Filter.Eventually.of_forall hcanK) (hacc_ev ε₁ hε₁) hordE hradE hsep hT₀
  have hb := ObservedHistory.hbcadC_of_guarded2T (Cg := Cg)
    (pF := fun n => pF.rescale (c n) (hc n)) (p := q) (Q := Q) (tK := fun n => (Tn n : ℝ))
    hεle hκU hphi (by linarith)
    hG (fun n i => (records (ind n) i).rescale (c n) (hc n)) hHI hcanK hδF hacc hrad
    hord hscaleK hbirthA hpinchK0 hslabK hpinchF hderF _ rfl ts ys R hR hRn1 hT₀' Tn aSeed haT
    hsT (fun _ => le_rfl) has p seedTrace L hL hwin ρV hρV hdistQC hC2 r hgood hroom hdistσ hκR
    hκRF hrX hsmallX hclockX (fun _ => 0) (fun _ => le_rfl)
    (fun n => ObservedHistory.hpin_rescaled_of_records F records ind c hc n) hRa T₀X hT₀X hOldX
  obtain ⟨ε₀, hε₀, hmain⟩ := ObservedHistory.exists_subseq_forall_depthExtendable_of_anyTimeWithCurvatureLowerBound _ _ ts ys R hR
    hRlim hsurvive hanchor0 hextend hr₀ hw hseed hκ ρnc hradii hkappaC hPhi hpinch hε hεX hεN hb
    Tn aSeed haT hsT has p seedTrace L hL hgood hwin rfl r hhalf htime hsmall hclock hRr le_rfl
    (Filter.Eventually.of_forall fun n => ObservedHistory.hpin_rescaled_of_records F records ind c hc n) q T₀
    recordsK (Filter.Eventually.of_forall hcanK) hordE hradE hsep hT₀
  exact hmain (hacc_ev ε₀ hε₀)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.forall_subseq_depthExtendable_truncated_conditional
    {Cg : ℝ} (hCg : 4 ≤ Cg)
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (ind : ℕ → ℕ)
    (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n)
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u})
    (hKF : K = fun n => (F.tower.history (ind n)).rescale (c n) (hc n))
    (Hs : ℕ → ObservedHistory.{u})
    (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier)
    (R : ℕ → ℝ)
    (hRn1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    {Cst : ℝ≥0}
    (hsurvive : ∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (A / Real.sqrt (R n)),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n) →
        (Hs n).isTracedRegion (ts n) (ys n) (A / Real.sqrt (R n)) (T / R n) (K * R n))
    (hanchor0 : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (A / Real.sqrt (R n)),
        metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n)
    (hextend : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
      (∀ T : ℝ, 0 < T → T < Tstar → ObservedHistory.DepthExtendable Hs ts ys R σ T) →
      (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((Hs (σ i)).stageMetric
          ((Hs (σ i)).activeStage (ts (σ i))) (ts (σ i))) (ys (σ i))
          (A / Real.sqrt (R (σ i))),
      ∀ (w : Icc (0 : ℝ) (Hs (σ i)).horizon),
        (w : ℝ) = ts (σ i) - T' / R (σ i) →
      ∀ (hwt : w ≤ ts (σ i))
        (Bt : Surgery.Topology.BackwardPointTrace (Hs (σ i)) ((Hs (σ i)).activeStage w)
          ((Hs (σ i)).activeStage (ts (σ i)))
          ((Hs (σ i)).activeStage_mono hwt) x),
        metricScalarAt ((Hs (σ i)).stageMetric ((Hs (σ i)).activeStage w) w)
          (Bt.point ((Hs (σ i)).activeStage w) le_rfl
            ((Hs (σ i)).activeStage_mono hwt)) ≤
          M * R (σ i)) →
      ObservedHistory.DepthExtendable Hs ts ys R σ (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1))))
    {r₀ w : ℝ}
    (hr₀ : 0 < r₀)
    (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
            ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
            (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (r₀ / Real.sqrt (R n))))
    {κ : ℝ}
    (hκ : 0 < κ)
    (ρnc : ℕ → ℝ)
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hkappaC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T K : ℝ, 0 < D → 0 < T → 0 ≤ K →
        (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * D / Real.sqrt (R n))
          (T / R n) (K * R n)) → ∀ᶠ n in map φ atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Hs n).isParabolicallyRmControlledBall v
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'')
    {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          curvatureOperatorLowerBoundAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
            (metricAlgebraicCurvatureTensorAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
            (Phi (metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))))
    {ε : ℝ}
    (hε : 0 < ε)
    (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u})
    (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    {C1' C2' : ℝ}
    {Ctime' : ℝ≥0}
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, ts n ≤ Tn n)
    (has : ∀ n, aSeed n ≤ ts n)
    (p : ∀ n, ((Hs n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (Tn n)) ((Hs n).activeStage_mono (haT n)) (p n))
    (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ ts n),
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
        (Hs n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ ts n - T / R n)
    (hKh : Hs = fun n => (K n).toHistory)
    (r : ℕ → ℝ)
    (hhalf : ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (ts n : ℝ))
    (htime : ∀ᶠ n in atTop, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ᶠ n in atTop, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (p n) (r n))
    (hclock : ∀ᶠ n in atTop, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    {pF : Surgery.Topology.CutoffParameters}
    (records : ∀ n (e : Fin (F.tower.history n).eventCount),
      Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory e pF)
    (q : ℕ → Surgery.Topology.CutoffParameters)
    (T₀ : ℕ → ℝ)
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (q n))
    (hsep : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        (ts n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale)
    (hT₀ : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀ n ≤ (ts n : ℝ) - T / R n)
    (hεle : ε ≤ Surgery.Topology.coneAccuracy)
    {κU : ℝ}
    (hκU : 0 < κU)
    {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {Q : ℕ → ℝ}
    {G : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon →
      ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n h, G n h = ((K n).finalSlab h).restrictIncoming le_rfl h le_rfl)
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x)
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (pF.rescale (c n) (hc n)).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1))
    (hacc : ∀ n : ℕ, (q n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (q n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (q n).modelOrder)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b,
      1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (hslabK : ∀ n (j₀ : Fin (K n).eventCount),
      ((K n).toHistory.event j₀).incoming.DerivativeBoundBefore Ctime' (Q n)
        (min ((K n).time j₀.succ) (Tn n : ℝ)))
    (hpinchF : ∀ n h, Perelman.PhiAlmostNonnegative (G n h).flow
      (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi)
    (hderF : ∀ n h, (G n h).DerivativeBoundBefore Ctime' (Q n) (min (K n).horizon (Tn n : ℝ)))
    (ρV : ℕ → ℝ)
    (hρV : Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop)
    (hC2 : 0 ≤ C2')
    {Aκ : ℝ}
    (hroom : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ ts n - L n ^ 2 / R n)
    (hdistσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
          ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
            ((Hs n).activeStage_mono (hsT n))) (ys n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r n))
    (hκR : ∀ᶠ n in atTop, ∀ (j : Fin (Hs n).eventCount) (c : ((Hs n).stage j.castSucc).Carrier)
      (U : Set ((Hs n).stage j.castSucc).Carrier) (a t ρU : ℝ),
      (Tn n : ℝ) - r n ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time j.castSucc < τ → (τ : ℝ) < (Hs n).time j.succ →
        ∀ z ∈ U, ∀ zz cc : ((Hs n).stageAt τ).Carrier, HEq zz z → HEq cc c →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ) cc zz <
            ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time j.castSucc < τ → (τ : ℝ) < (Hs n).time j.succ →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Hs n).stageAt τ).Carrier, HEq cc c →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ)
              ((seedTrace n).point ((Hs n).activeStage τ) ((Hs n).activeStage_mono hav)
                ((Hs n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
            ENNReal.ofReal (Aκ * r n)) →
      ∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time j.castSucc < τ → (τ : ℝ) < (Hs n).time j.succ →
        ∀ z ∈ U, ∀ zz : ((Hs n).stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ ρV n → (Hs n).isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κU * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt τ).Carrier
              ((Hs n).stageMetric ((Hs n).activeStage τ) τ)
              (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ) zz b))
    (hκRF : ∀ᶠ n in atTop, ∀ (c : ((Hs n).stage (Fin.last (Hs n).eventCount)).Carrier)
      (U : Set ((Hs n).stage (Fin.last (Hs n).eventCount)).Carrier) (a t ρU : ℝ),
      (Tn n : ℝ) - r n ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time (Fin.last (Hs n).eventCount) < τ → (τ : ℝ) < (Hs n).horizon →
        ∀ z ∈ U, ∀ zz cc : ((Hs n).stageAt τ).Carrier, HEq zz z → HEq cc c →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ) cc zz <
            ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time (Fin.last (Hs n).eventCount) < τ → (τ : ℝ) < (Hs n).horizon →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Hs n).stageAt τ).Carrier, HEq cc c →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ)
              ((seedTrace n).point ((Hs n).activeStage τ) ((Hs n).activeStage_mono hav)
                ((Hs n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
            ENNReal.ofReal (Aκ * r n)) →
      ∀ (τ : Icc (0 : ℝ) (Hs n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Hs n).time (Fin.last (Hs n).eventCount) < τ → (τ : ℝ) < (Hs n).horizon →
        ∀ z ∈ U, ∀ zz : ((Hs n).stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ ρV n → (Hs n).isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κU * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt τ).Carrier
              ((Hs n).stageMetric ((Hs n).activeStage τ) τ)
              (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage τ) τ) zz b))
    {rX : ℝ}
    (hrX : 0 < rX)
    (hsmallX : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (p n) rX)
    (hclockX : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - rX ^ 2)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (T₀X : ℕ → ℝ)
    (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (hOldX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      ((Hs n).event e).old = ((Hs n).event e).transition.trace.retainedCore) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ T : ℝ, 0 < T → ObservedHistory.DepthExtendable Hs ts ys R (φ ∘ ψ) T := by
  intro φ hφ
  subst hKF
  subst hKh
  have hφn : ∀ n, n ≤ φ n := hφ.id_le
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hD⟩ := ObservedHistory.exists_subseq_forall_depthExtendable_truncated_conditional hCg
    (Q := fun n => Q (φ n)) (G := fun n => G (φ n)) (a₀ := fun n => a₀ (φ n))
    F (fun n => ind (φ n)) (fun n => c (φ n)) (fun n => hc (φ n)) _ rfl _
    (fun n => ts (φ n)) (fun n => ys (φ n)) (fun n => R (φ n))
    (fun n => le_trans (by exact_mod_cast Nat.add_le_add_right (hφn n) 1) (hRn1 (φ n)))
    (fun A T Q hA hT hQ h4 => by
      obtain ⟨K, hK, hev⟩ := hsurvive A T Q hA hT hQ h4
      exact ⟨K, hK, hφt.eventually hev⟩)
    (fun A hA => by
      obtain ⟨Q, hQ, hev⟩ := hanchor0 A hA
      exact ⟨Q, hQ, hφt.eventually hev⟩)
    (fun σ hσ Tstar M h1 h2 hD hw => hextend (φ ∘ σ) (hφ.comp hσ) Tstar M h1 h2 hD hw)
    hr₀ hw (hφt.eventually hseed) hκ (fun n => ρnc (φ n)) (hradii.comp hφt)
    (fun φ' hφ' D T K hD hT hK h => hkappaC (φ ∘ φ') (hφ.comp hφ') D T K hD hT hK h)
    hPhi (fun D T hD hT => hφt.eventually (hpinch D T hD hT)) hε hεX hεN
    (fun n => Tn (φ n)) (fun n => aSeed (φ n)) (fun n => haT (φ n)) (fun n => hsT (φ n))
    (fun n => has (φ n)) (fun n => p (φ n)) (fun n => seedTrace (φ n)) (fun n => L (φ n))
    (hL.comp hφt) (fun n => hgood (φ n)) (fun T hT => hφt.eventually (hwin T hT)) rfl
    (fun n => r (φ n)) (hφt.eventually hhalf) (hφt.eventually htime) (hφt.eventually hsmall)
    (hφt.eventually hclock) (hRr.comp hφt) records (fun n => q (φ n)) (fun n => T₀ (φ n))
    (fun n => recordsK (φ n)) (fun T hT C hC => hφt.eventually (hsep T hT C hC))
    (fun T hT => hφt.eventually (hT₀ T hT)) hεle hκU hphi
    (fun n => hG (φ n)) (fun n => hHI (φ n)) (fun n => hcanK (φ n))
    (fun n i hi => (hδF (φ n) i hi).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφn n) 1)))
    (fun n => (hacc (φ n)).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφn n) 1)))
    (fun n => le_trans (by exact_mod_cast Nat.add_le_add_right (hφn n) 1) (hrad (φ n)))
    (fun n => le_trans (Nat.add_le_add_right (hφn n) 2) (hord (φ n)))
    (fun n i hi b => (DifferentialGeometry.Analysis.Order.succ_mul_max_mono (hφn n) _).trans (hscaleK (φ n) i hi b))
    (hφt.eventually hbirthA) (fun n => hpinchK0 (φ n)) (fun n => hslabK (φ n))
    (fun n => hpinchF (φ n)) (fun n => hderF (φ n)) (fun n => ρV (φ n)) (hρV.comp hφt) hC2
    (fun n => hroom (φ n)) (hφt.eventually hdistσ) (hφt.eventually hκR)
    (hφt.eventually hκRF) hrX (fun n => hsmallX (φ n)) (fun n => hclockX (φ n))
    (fun n => hRa (φ n)) (fun n => T₀X (φ n)) (fun n => hT₀X (φ n)) (fun n => hOldX (φ n))
  exact ⟨ψ, hψ, fun T hT => hD T hT⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime
end
end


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

def truncatedDriverResidualWithScalarLowerBoundWithoutTerminalSlab {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q) (Cg ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (εb C1b C2b : ℝ) (Ctimeb : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) : Prop :=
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
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl εb C1b C2b Ctimeb (σ k) (y k)) →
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
              Cg * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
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
          ∃ (Cst : ℝ≥0),
          (∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
            ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
              (∀ z ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
                  (A / Real.sqrt (R n)),
                metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) z ≤ Q * R n) →
              (Kh n).isTracedRegion (σ n) (y n) (A / Real.sqrt (R n)) (T / R n) (K * R n)) ∧
          (∀ σs : ℕ → ℕ, StrictMono σs → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
            (∀ T : ℝ, 0 < T → T < Tstar → DepthExtendable Kh σ y R σs T) →
            (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
            ∀ x ∈ riemannianBallOf ((Kh (σs i)).stageMetric
                ((Kh (σs i)).activeStage (σ (σs i))) (σ (σs i))) (y (σs i))
                (A / Real.sqrt (R (σs i))),
            ∀ (w : Icc (0 : ℝ) (Kh (σs i)).horizon),
              (w : ℝ) = σ (σs i) - T' / R (σs i) →
            ∀ (hwt : w ≤ σ (σs i))
              (Bt : Surgery.Topology.BackwardPointTrace (Kh (σs i)) ((Kh (σs i)).activeStage w)
                ((Kh (σs i)).activeStage (σ (σs i)))
                ((Kh (σs i)).activeStage_mono hwt) x),
              metricScalarAt ((Kh (σs i)).stageMetric ((Kh (σs i)).activeStage w) w)
                (Bt.point ((Kh (σs i)).activeStage w) le_rfl
                  ((Kh (σs i)).activeStage_mono hwt)) ≤
                M * R (σs i)) →
            DepthExtendable Kh σ y R σs (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1)))) ∧
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1)
              ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ ≤
            ((recordsK n i hi).static b).neck.scale) ∧
          (∀ᶠ n in atTop, ∀ i hi b,
            1 ≤ a₀ / c n * ((recordsK n i hi).static b).neck.scale) ∧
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

theorem truncated_driver_residual_without_terminal_slab_of_truncated_driver_residual {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F :
    DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q) (Cg ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (εb C1b C2b : ℝ) (Ctimeb : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ)
    (h : truncatedDriverResidualWithScalarLowerBound F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀) :
    truncatedDriverResidualWithScalarLowerBoundWithoutTerminalSlab F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀ := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨qK, T₀K, recK, hsep, hT₀K, hcanK, hacc, hrad, hord, Cst, hsurv, hext, hscaleK,
    hbirthA, -, θ₀, hθ₀, hsepρ⟩ :=
    h A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt
  exact ⟨qK, T₀K, recK, hsep, hT₀K, hcanK, hacc, hrad, hord, Cst, hsurv, hext, hscaleK,
    hbirthA, θ₀, hθ₀, hsepρ⟩

theorem exists_cutoff_records_and_depth_extendable_of_truncated_driver_residual_without_terminal_slab {Cg : ℝ} (hCg : 4 ≤ Cg)
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    (hεle : ε ≤ Surgery.Topology.coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (ha₀ : 0 < a₀)
    (hHI0 : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1))
    (hres : truncatedDriverResidualWithScalarLowerBoundWithoutTerminalSlab F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀) :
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
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl εb C1b C2b Ctimeb (σ k) (y k)) →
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
              Cg * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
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
          ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
            ∀ T : ℝ, 0 < T → ObservedHistory.DepthExtendable Kh σ y R (φ ∘ ψ) T := by
  obtain ⟨Phi, hPhi, hP⟩ := hpinch_of_initial.{u} (A := (1 : ℝ)) one_pos
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨qK, T₀K, recK, hsep, hT₀K, hcanK, hacc, hrad, hord, Cst, hsurv, hext, hscaleK,
    hbirthA, θ₀, hθ₀, hsepρ⟩ :=
    hres A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt
  obtain ⟨G, hG⟩ : ∃ G : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon →
      ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
        ((K n).time (Fin.last (K n).eventCount)) (K n).horizon,
      ∀ n h, G n h = ((K n).finalSlab h).restrictIncoming le_rfl h le_rfl :=
    ⟨fun n h => ((K n).finalSlab h).restrictIncoming le_rfl h le_rfl, fun _ _ => rfl⟩
  obtain ⟨hslab0, hderF0⟩ := DifferentialGeometry.RicciFlow.LongTime.hkernelDtT_of_supply hder le_rfl hanti
    q.neckRadius_pos ind c hc (fun n => (q.neckRadius (c n * (Tn n : ℝ)) ^ 2)⁻¹)
    (fun n => c n * (Tn n : ℝ)) (fun _ => le_rfl)
  have hTc : ∀ n, c n * (Tn n : ℝ) / c n = (Tn n : ℝ) := fun n =>
    mul_div_cancel_left₀ _ (hc n).ne'
  have hQe : ∀ n, c n * (q.neckRadius (c n * (Tn n : ℝ)) ^ 2)⁻¹ =
      ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ := fun n =>
    (Surgery.Topology.RetainedCoreHistory.neckRadius_rescale_inv_sq (hc n) q (Tn n : ℝ)).symm
  have hslabK : ∀ n (j₀ : Fin (K n).eventCount),
      ((K n).toHistory.event j₀).incoming.DerivativeBoundBefore Ctime
        ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹
        (min ((K n).time j₀.succ) (Tn n : ℝ)) := fun n j₀ => by
    have h := hslab0 n j₀
    beta_reduce at h
    rwa [hQe n, hTc n] at h
  have hderF : ∀ n h, (G n h).DerivativeBoundBefore Ctime
      ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹
      (min (K n).horizon (Tn n : ℝ)) := fun n hf => by
    have h := hderF0 n hf
    beta_reduce at h
    rw [hQe n, hTc n] at h
    rw [hG n hf]
    exact h
  obtain ⟨T₁, hT₁a, hT₁b, hT₁c, hT₁ev⟩ : ∃ T₁ : ℕ → ℝ, (∀ n, 1 ≤ T₁ n) ∧
      (∀ n, T₀ n / c n ≤ T₁ n) ∧ (∀ n, T₀K n ≤ T₁ n) ∧
      ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₁ n ≤ (σ n : ℝ) - T / R n := by
    refine ⟨fun n => max (max 1 (T₀ n / c n)) (T₀K n),
      fun n => (le_max_left _ _).trans (le_max_left _ _),
      fun n => (le_max_right _ _).trans (le_max_left _ _), fun n => le_max_right _ _, ?_⟩
    intro T hT
    filter_upwards [hT₀K T hT, hwin T hT] with n hn1 hn2
    refine max_le (max_le ?_ ?_) hn1
    · exact (h1 n).trans hn2
    · have : T₀ n / c n ≤ (aSeed n : ℝ) := (div_le_iff₀ (hc n)).2 (by rw [mul_comm]; exact hlate n)
      exact this.trans hn2
  let recK' : ∀ n (i : Fin (K n).eventCount), T₁ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n) :=
    fun n i hi => recK n i ((hT₁c n).trans hi)
  have hsep' : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₁ n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) < ((recK' n i hi).static b).neck.scale :=
    fun T hT C hC => (hsep T hT C hC).mono fun n hn i hi b hlt => hn i ((hT₁c n).trans hi) b hlt
  have hcanK' : ∀ n i hi b, ((recK' n i hi).static b).hasCanonicalWindow :=
    fun n i hi b => hcanK n i _ b
  have hscaleK' : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1)
      ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ ≤
      ((recK' n i hi).static b).neck.scale := fun n i hi b => hscaleK n i _ b
  have hbirthA' : ∀ᶠ n in atTop, ∀ i hi b,
      1 ≤ a₀ / c n * ((recK' n i hi).static b).neck.scale :=
    hbirthA.mono fun n hn i hi b => hn i _ b
  choose j hjt htj using hev
  have hσH : ∀ k, (σ k : ℝ) < (Kh k).horizon := fun k =>
    lt_of_lt_of_le (htj k) ((Kh k).time_le_horizon_at _)
  have hA0 : (0 : ℝ) < A := lt_trans zero_lt_one hA
  have hR1 : ∀ k, (1 : ℝ) ≤ R k := fun k =>
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg k)) (hRr k)
  obtain ⟨κ, hκ, Tf, hsup⟩ := hfresh (A + 3 + 7) (add_pos (add_pos hA0 (by norm_num)) (by norm_num))
  have hsupK := DifferentialGeometry.RicciFlow.LongTime.fresh_rescale_adapter hsup ind c hc
  have hprep0 := fun k => ObservedHistory.freshK_prep hanti (Ho k) (Tno k) (pTo k) (hr k)
    hA0 (Tno k).2.1 (h2r k) (hvolo k) (hR1 k) (hRρ k)
  have hTf : ∀ᶠ k in atTop, Tf / c k ≤ (Tn k : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge Tf
    filter_upwards [eventually_ge_atTop N] with k hkN
    have h1' : (N : ℝ) ≤ k := by exact_mod_cast hkN
    exact div_le_div_of_nonneg_right
      (le_trans hN (le_trans h1' (le_trans (le_add_of_nonneg_right zero_le_one) (hk k)))) (hc k).le
  have ha₀K : ∀ n, 0 < a₀ / c n := fun n => div_pos ha₀ (hc n)
  have hHIK : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ / c n) x ∧
      -3 / (a₀ / c n) ≤ metricScalarAt ((K n).initialMetric 0) x :=
    fun n => (F.tower.history (ind n)).inFixedHamiltonIveyRegion_rescale (hc n) (hHI0 (ind n))
  have hrecF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (q.rescale (c n) (hc n)) :=
    fun n i => (records (ind n) i).rescale (c n) (hc n)
  have hPK := hP K (fun n => q.rescale (c n) (hc n)) hrecF (fun n => a₀ / c n)
  have hP1 := hPK T₁ ha₀K (fun n => le_trans (hT₁a n) (le_add_of_nonneg_left (ha₀K n).le)) hHIK
  have hpinchK0 := hP1.1
  have hGinit : ∀ n h, (G n h).flow.metric ((K n).time (Fin.last (K n).eventCount)) =
      (K n).initialMetric (Fin.last (K n).eventCount) := fun n h => by
    rw [hG n h]
    exact (K n).toHistory.final_initial h
  have hpinchF : ∀ n h, Perelman.PhiAlmostNonnegative (G n h).flow
      (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₁ n)) Phi :=
    fun n h => (hP (fun _ => K n) (fun _ => q.rescale (c n) (hc n)) (fun _ => hrecF n)
      (fun _ => a₀ / c n) (fun _ => T₁ n) (fun _ => ha₀K n)
      (fun _ => le_trans (hT₁a n) (le_add_of_nonneg_left (ha₀K n).le)) (fun _ => hHIK n)).2
      (fun _ => (K n).horizon) (fun _ => G n h) (fun _ => hGinit n h) 0
  have hpinchK0' : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩
        Ici ((Tn n : ℝ) - (1 : ℝ) ^ (2 : ℕ) / 2)) Phi :=
    (hPK (fun n => (Tn n : ℝ) - (1 : ℝ) ^ (2 : ℕ) / 2) ha₀K
      (fun n => by
        have h2 := (hprep0 n).2.1
        have h3 := (ha₀K n).le
        simp only [one_pow, mul_one] at h2 ⊢
        linarith only [h2, h3]) hHIK).1
  have hpinch : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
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
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)))) := by
    intro D T _ hT
    filter_upwards [hT₁ev T hT] with n hn x _ v hvt hv tr
    have hvh : (v : ℝ) < (K n).horizon := lt_of_le_of_lt hvt (hσH n)
    exact ObservedHistory.curvatureOperatorLowerBoundAt_of_slabwise_pinching (K n) (hpinchK0 n)
      (fun h => by rw [← hG n h]; exact hpinchF n h) v (hn.trans hv) hvh _
  have hsupA : ∀ Aseed : ℝ, 1 < Aseed → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ,
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (k : ℕ),
        PickedBallKappaSeed.KappaSeedWindowFwd
          (fun w => q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k)) (Aseed + 7) κ
          (Tf / c k) ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory := by
    intro Aseed hAs
    obtain ⟨κ, hκ, Tf, hsup⟩ := hfresh (Aseed + 7) (add_pos (lt_trans zero_lt_one hAs) (by norm_num))
    exact ⟨κ, hκ, Tf, DifferentialGeometry.RicciFlow.LongTime.fresh_rescale_adapter hsup⟩
  have hanc := eventually_metricScalarAt_le_mul_on_ball_of_fineCanonicalWindows (le_trans (by norm_num : (2 : ℝ) ≤ 4) hCg) hεle hC2 hanti hder T₀ hsupA hPhi
    hθ₀ records hfine hA ind
    Tno pTo r hr hk h2r hsmo hvolo aSeed haT hclock h1 hsm hlate seedTrace σ y R hsT has L hRdef
    hRpos hRr hL hgood hwin hwin' hRρ hball hdistσ hpinchK0' j hjt htj (hsepρ j hjt htj)
  have hdσ' : ∀ᶠ k in atTop,
      riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
          ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
            ((Kh k).activeStage_mono (hsT k))) (y k) +
        ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3 + 3) * 1) :=
    hdistσ.mono fun k hk => hk.trans (ENNReal.ofReal_le_ofReal (by rw [mul_one, mul_one]; exact le_add_of_nonneg_right (by norm_num)))
  have hkap := ObservedHistory.hkappaC_driver_of_drv (Cg := Cg) (haT := haT) hC2 K hclock h1
    hsm seedTrace σ y R hsT has L hRpos hRr hL hgood hσH
    (fun k τ x => ObservedHistory.hpin_rescaled_of_records F records ind c hc k τ x)
    qK T₁ recK' hsep' hT₁ev hcanK' hacc hrad hord (add_pos hA0 (by norm_num) : (0 : ℝ) < A + 3)
    (fun k w => q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k)) (fun k => Tf / c k)
    hsupK hTf (fun k => by simpa using (hprep0 k).2.1) (fun k => (hprep0 k).2.2.1)
    (fun k => (hprep0 k).2.2.2)
    hwin hwin' hdσ'
  obtain ⟨Qa, hQa2, hQaev⟩ := hanc (2 * 1) (by norm_num)
  have hCst0 : (0 : ℝ) ≤ (Cst : ℝ) := NNReal.coe_nonneg Cst
  have hden : 0 < 4 * (Cst : ℝ) * Qa + 1 := by
    have h4 : (0 : ℝ) ≤ 4 * (Cst : ℝ) * Qa :=
      mul_nonneg (mul_nonneg (by norm_num) hCst0) (le_trans (by norm_num : (0 : ℝ) ≤ 2) hQa2)
    exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left h4)
  have hT0pos : 0 < 1 / (4 * (Cst : ℝ) * Qa + 1) := div_pos one_pos hden
  have hT04 : 4 * (Cst : ℝ) * Qa * (1 / (4 * (Cst : ℝ) * Qa + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one hden]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨K1, hK1, hev1⟩ := hsurv (2 * 1) (1 / (4 * (Cst : ℝ) * Qa + 1)) Qa (by norm_num) hT0pos
    hQa2 hT04
  have hTR1 : ∀ᶠ n in atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * 1 / Real.sqrt (R n))
      ((1 / (4 * (Cst : ℝ) * Qa + 1)) / R n) (K1 * R n) :=
    (hev1.and hQaev).mono fun n hn => hn.1 hn.2
  have hkap1 := hkap id strictMono_id 1 (1 / (4 * (Cst : ℝ) * Qa + 1)) K1 one_pos hT0pos hK1
    (by rw [Filter.map_id]; exact hTR1)
  rw [Filter.map_id] at hkap1
  have hr₀pos : 0 < min (min 1 (1 / (4 * (Cst : ℝ) * Qa + 1))) (1 / (K1 + 1)) :=
    lt_min (lt_min one_pos hT0pos) (by positivity)
  have hr₀1 : min (min 1 (1 / (4 * (Cst : ℝ) * Qa + 1))) (1 / (K1 + 1)) ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hr₀T : min (min 1 (1 / (4 * (Cst : ℝ) * Qa + 1))) (1 / (K1 + 1)) ≤
      1 / (4 * (Cst : ℝ) * Qa + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀K : min (min 1 (1 / (4 * (Cst : ℝ) * Qa + 1))) (1 / (K1 + 1)) * (K1 + 1) ≤ 1 := by
    have h := min_le_right (min 1 (1 / (4 * (Cst : ℝ) * Qa + 1))) (1 / (K1 + 1))
    have hK1' : 0 < K1 + 1 := by linarith only [hK1]
    calc _ ≤ 1 / (K1 + 1) * (K1 + 1) := mul_le_mul_of_nonneg_right h hK1'.le
      _ = 1 := by rw [one_div, inv_mul_cancel₀ hK1'.ne']
  have hctrl := hTR1.mono fun n hn => ObservedHistory.controlled_of_traced (Kh n) (σ n) (y n)
    (hRpos n) hK1 hr₀pos hr₀1 hr₀T hr₀K hn
  have hseed := ObservedHistory.hseed_of_tracedKappa_smallT hRpos (fun _ : ℕ => (1 : ℝ) / 200)
    hradii hT0pos hkap1 hr₀pos hctrl
  have hvolW : ∀ k, ENNReal.ofReal ((A + 3 + 7)⁻¹ * (1 : ℝ) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k)) (pT k) 1 :=
    fun k => le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (inv_anti₀ (add_pos hA0 (by norm_num)) (le_add_of_nonneg_right (by norm_num))) (by norm_num))) (hprep0 k).2.2.1
  have hκR := ObservedHistory.hκR_K Kh hκ.le (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 7) : A + 3 ≤ A + 3 + 7)
    (nr := fun k w => q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k)) hsupK Tn aSeed haT pT
    seedTrace (fun _ => 1) (fun _ => 1 / 200) hTf (fun k => by simpa using (hprep0 k).2.1) hsm
    hvolW hclock (fun _ => le_rfl) (fun k w h1 h2 => (hprep0 k).2.2.2 w h1 h2)
  have hκRF := ObservedHistory.hκRF_K Kh hκ.le (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 7) : A + 3 ≤ A + 3 + 7)
    (nr := fun k w => q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k)) hsupK Tn aSeed haT pT
    seedTrace (fun _ => 1) (fun _ => 1 / 200) hTf (fun k => by simpa using (hprep0 k).2.1) hsm
    hvolW hclock (fun _ => le_rfl) (fun k w h1 h2 => (hprep0 k).2.2.2 w h1 h2)
  refine ⟨qK, T₁, recK', hsep', hT₁ev, hcanK', hacc, hrad, hord, ?_⟩
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_mono hRr (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hRr2 : Tendsto (fun n => R n * (fun _ : ℕ => (1 : ℝ)) n ^ 2) atTop atTop := by
    simpa using hRlim
  have hhalf : ∀ᶠ n in atTop, (Tn n : ℝ) - (fun _ : ℕ => (1 : ℝ)) n ^ 2 / 2 ≤ (σ n : ℝ) :=
    (hwin' 1 one_pos).mono fun n hn => by
      have := div_pos one_pos (hRpos n)
      change (Tn n : ℝ) - 1 ^ 2 / 2 ≤ (σ n : ℝ)
      linarith only [hn, this]
  have htime : ∀ᶠ n in atTop, 2 * (fun _ : ℕ => (1 : ℝ)) n ^ 2 < (Tn n : ℝ) :=
    Filter.Eventually.of_forall fun n => (hprep0 n).2.1
  have hRa : ∀ n, 1 ≤ R n * aSeed n := fun n =>
    one_le_mul_of_one_le_of_one_le (hR1 n) (h1 n)
  have hδF' : ∀ n (i : Fin (K n).eventCount), T₁ n ≤ (K n).time i.succ →
      (q.rescale (c n) (hc n)).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1) :=
    fun n i hi => Surgery.Topology.RetainedCoreHistory.hδF_rescale (F.tower.history (ind n)) (hc n)
      (fun i' hi' => hT₀δ n _ hi') i (max_le (hT₁a n) (hT₁b n) |>.trans hi)
  exact ObservedHistory.forall_subseq_depthExtendable_truncated_conditional hCg
    (G := G)
    (Q := fun n => ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹)
    (a₀ := fun n => a₀ / c n) (Aκ := A + 3) (pF := q) (rX := 1)
    F ind c hc K rfl Kh σ y R hRr hsurv hanc hext hr₀pos hκ hseed hκ (fun _ => 1 / 200) hradii
    hkap hPhi hpinch hε hεX hεN Tn aSeed haT hsT has pT seedTrace L hL hgood hwin rfl
    (fun _ => 1) hhalf htime (Filter.Eventually.of_forall hsm)
    (Filter.Eventually.of_forall hclock) hRr2
    records qK T₁ recK' hsep' hT₁ev hεle hκ hPhi hG hHIK hcanK' hδF' hacc hrad hord
    hscaleK' hbirthA' hpinchK0 hslabK hpinchF hderF (fun _ => 1 / 200) hradii hC2 hroom hdistσ hκR
    hκRF one_pos hsm hclock hRa (fun _ => 0) (ObservedHistory.hT₀X_zero aSeed)
    (ObservedHistory.hOldX_kernel K _)

theorem depth_extendable_of_truncated_driver_residual_without_terminal_slab {Cg : ℝ} (hCg : 4 ≤ Cg)
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    (hεle : ε ≤ Surgery.Topology.coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (ha₀ : 0 < a₀)
    (hHI0 : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1))
    (hres : truncatedDriverResidualWithScalarLowerBoundWithoutTerminalSlab F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀) :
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
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl εb C1b C2b Ctimeb (σ k) (y k)) →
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
              Cg * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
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
        (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
            ∀ T : ℝ, 0 < T → DepthExtendable Kh σ y R (φ ∘ ψ) T) := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := exists_cutoff_records_and_depth_extendable_of_truncated_driver_residual_without_terminal_slab hCg hε hεX hεN hεle hC2
    hanti hder
    hfresh records hfine ha₀ hHI0 hT₀δ hres A hA ind Tno pTo r hr hk h2r hsmo hvolo aSeed haT
    hclock h1 hsm hlate
      seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
      hball hdistσ hev hlt
  exact h

end DifferentialGeometry.RicciFlow.LongTime
