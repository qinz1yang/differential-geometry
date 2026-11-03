module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthExtendability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualDepthExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualScalarLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualTruncated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualTruncatedScalarLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualAtHorizon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthExtensionDriverResidualWithScalarCurvatureBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthExtensionDriverResidualWithTimeDerivative

@[expose] public section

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

open DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory (DepthExtendable)

def DrvHfinE {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : CutoffParameters) (Cg ε C1 C2 : ℝ) (Ctime : ℝ≥0) (εb C1b C2b : ℝ) (Ctimeb : ℝ≥0)
    (T₀ Qt : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
        ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon

def DrvQSlabE {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : CutoffParameters) (Cg ε C1 C2 : ℝ) (Ctime : ℝ≥0) (εb C1b C2b : ℝ) (Ctimeb : ℝ≥0)
    (T₀ Qt : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
        ∃ (qK : ℕ → CutoffParameters) (T₀K : ℕ → ℝ)
          (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
            GeometricCutoffRecord (K n).toHistory i (qK n)),
          (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀K n ≤ (σ n : ℝ) - T / R n) ∧
          ∃ (Q : ℕ → ℝ),
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
            ((recordsK n i hi).static b).neck.scale) ∧
          (∀ n, (K n).EventSlabsDerivative Ctime (Q n) (Fin.last (K n).eventCount))

theorem last_event_lt_horizon_of_depth_extension_residual
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h : driverResidualAtHorizon F q records ε C1 C2 Ctime T₀ Qt) :
    DrvHfinE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h
    A hA ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11
    h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨r₀, w, hrw⟩ := hCst.2.2
  obtain ⟨Phi, hPhi⟩ := hrw.2.2.2
  obtain ⟨κU, phi, hpinch⟩ := hPhi.2.2
  obtain ⟨Q, a₀K, hQ⟩ := hpinch.2.2
  obtain ⟨hfin, _⟩ := hQ.2.2.2.2.2.2.1
  exact hfin

theorem not_driverResidualAtHorizon_of_not_last_event_lt_horizon
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hbad : ¬ DrvHfinE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt) :
    ¬ driverResidualAtHorizon F q records ε C1 C2 Ctime T₀ Qt :=
  fun h => hbad (last_event_lt_horizon_of_depth_extension_residual h)

theorem qslabTel_of_E
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h : driverResidualAtHorizon F q records ε C1 C2 Ctime T₀ Qt) :
    DrvQSlabE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h
    A hA ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11
    h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨r₀, w, hrw⟩ := hCst.2.2
  obtain ⟨Phi, hPhi⟩ := hrw.2.2.2
  obtain ⟨κU, phi, hpinch⟩ := hPhi.2.2
  obtain ⟨Q, a₀K, hQ⟩ := hpinch.2.2
  exact ⟨qK, T₀K, recK, hbase.2.1, Q, hQ.2.2.1, hQ.2.2.2.2.2.1⟩

theorem not_driverResidualAtHorizon_of_not_eventSlabDerivativeResidual
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hbad : ¬ DrvQSlabE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt) :
    ¬ driverResidualAtHorizon F q records ε C1 C2 Ctime T₀ Qt :=
  fun h => hbad (qslabTel_of_E h)

theorem hfinTel_of_E
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h : driverResidualWithTimeDerivative F q records ε C1 C2 Ctime T₀ Qt) :
    DrvHfinE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h
    A hA ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11
    h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨r₀, w, hrw⟩ := hCst.2.2
  obtain ⟨Phi, hPhi⟩ := hrw.2.2.2
  obtain ⟨κU, phi, hpinch⟩ := hPhi.2.2
  obtain ⟨a₀K, ha₀K⟩ := hpinch.2.2
  obtain ⟨hfin, _⟩ := ha₀K.2.2.2.2.2.1
  exact hfin

theorem not_timeDerivativeDriverResidualEstimate_of_not_last_event_lt_horizon
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hbad : ¬ DrvHfinE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt) :
    ¬ driverResidualWithTimeDerivative F q records ε C1 C2 Ctime T₀ Qt :=
  fun h => hbad (hfinTel_of_E h)

theorem last_event_lt_horizon_of_subsequential_depth_extension_residual
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (h : subsequentialDepthExtensionResidual F q records ε C1 C2 Ctime T₀ Qt a₀) :
    DrvHfinE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h A hA
    ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨Q, hQ⟩ := hCst.2.2
  obtain ⟨hfin, _⟩ := hQ.2.2.2.1
  exact hfin

theorem not_subsequentialDepthExtensionResidual_of_not_last_event_lt_horizon
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hbad : ¬ DrvHfinE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt) :
    ¬ subsequentialDepthExtensionResidual F q records ε C1 C2 Ctime T₀ Qt a₀ :=
  fun h => hbad (last_event_lt_horizon_of_subsequential_depth_extension_residual h)

theorem eventSlabsDerivative_of_subsequentialDepthExtensionResidual
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (h : subsequentialDepthExtensionResidual F q records ε C1 C2 Ctime T₀ Qt a₀) :
    DrvQSlabE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h A hA
    ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨Q, hQ⟩ := hCst.2.2
  exact ⟨qK, T₀K, recK, hbase.2.1, Q, hQ.1, hQ.2.2.1⟩

theorem not_subsequentialDepthExtensionResidual_of_not_eventSlabDerivativeResidual
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hbad : ¬ DrvQSlabE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt) :
    ¬ subsequentialDepthExtensionResidual F q records ε C1 C2 Ctime T₀ Qt a₀ :=
  fun h => hbad (eventSlabsDerivative_of_subsequentialDepthExtensionResidual h)

theorem last_event_lt_horizon_of_depth_extension_residual_with_age
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (h : DrvResE2 F q records ε C1 C2 Ctime T₀ Qt a₀) :
    DrvHfinE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h A hA ind Tno
    pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11 h12 h13 h14
    h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨hfin, _⟩ := hCst.2.2.2.2.1
  exact hfin

theorem not_driverResidualEstimateWithAge_of_not_last_event_lt_horizon
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hbad : ¬ DrvHfinE F q 4 ε C1 C2 Ctime ε C1 C2 Ctime T₀ Qt) :
    ¬ DrvResE2 F q records ε C1 C2 Ctime T₀ Qt a₀ :=
  fun h => hbad (last_event_lt_horizon_of_depth_extension_residual_with_age h)

theorem hfinTel_of_E_Cg
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h : DrvResE_Cg F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    DrvHfinE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h
    A hA ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11
    h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨r₀, w, hrw⟩ := hCst.2.2
  obtain ⟨Phi, hPhi⟩ := hrw.2.2.2
  obtain ⟨κU, phi, hpinch⟩ := hPhi.2.2
  obtain ⟨Q, a₀K, hQ⟩ := hpinch.2.2
  obtain ⟨hfin, _⟩ := hQ.2.2.2.2.2.2.1
  exact hfin

theorem not_driverResidualEstimateWithCurvatureLowerBound_of_not_last_event_lt_horizon
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hbad : ¬ DrvHfinE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    ¬ DrvResE_Cg F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt :=
  fun h => hbad (hfinTel_of_E_Cg h)

theorem qslabTel_of_E_Cg
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h : DrvResE_Cg F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    DrvQSlabE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h
    A hA ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11
    h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨r₀, w, hrw⟩ := hCst.2.2
  obtain ⟨Phi, hPhi⟩ := hrw.2.2.2
  obtain ⟨κU, phi, hpinch⟩ := hPhi.2.2
  obtain ⟨Q, a₀K, hQ⟩ := hpinch.2.2
  exact ⟨qK, T₀K, recK, hbase.2.1, Q, hQ.2.2.1, hQ.2.2.2.2.2.1⟩

theorem not_driverResidualEstimateWithCurvatureLowerBound_of_not_eventSlabDerivativeResidual
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hbad : ¬ DrvQSlabE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    ¬ DrvResE_Cg F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt :=
  fun h => hbad (qslabTel_of_E_Cg h)

theorem last_event_lt_horizon_of_timeDerivativeDriverResidualEstimateWithCurvatureLowerBound
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h : timeDerivativeDriverResidualEstimateWithCurvatureLowerBound F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    DrvHfinE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h
    A hA ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11
    h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨r₀, w, hrw⟩ := hCst.2.2
  obtain ⟨Phi, hPhi⟩ := hrw.2.2.2
  obtain ⟨κU, phi, hpinch⟩ := hPhi.2.2
  obtain ⟨a₀K, ha₀K⟩ := hpinch.2.2
  obtain ⟨hfin, _⟩ := ha₀K.2.2.2.2.2.1
  exact hfin

theorem not_timeDerivativeDriverResidualEstimateWithCurvatureLowerBound_of_not_last_event_lt_horizon
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hbad : ¬ DrvHfinE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    ¬ timeDerivativeDriverResidualEstimateWithCurvatureLowerBound F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt :=
  fun h => hbad (last_event_lt_horizon_of_timeDerivativeDriverResidualEstimateWithCurvatureLowerBound h)

theorem hfinTel_of_E2_Cg
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (h : DrvResE2_Cg F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀) :
    DrvHfinE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h A hA
    ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨Q, hQ⟩ := hCst.2.2
  obtain ⟨hfin, _⟩ := hQ.2.2.2.1
  exact hfin

theorem not_driverResidualEstimateWithAgeAndCurvatureLowerBound_of_not_last_event_lt_horizon
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hbad : ¬ DrvHfinE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    ¬ DrvResE2_Cg F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀ :=
  fun h => hbad (hfinTel_of_E2_Cg h)

theorem qslabTel_of_E2_Cg
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (h : DrvResE2_Cg F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀) :
    DrvQSlabE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h A hA
    ind Tno pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨Q, hQ⟩ := hCst.2.2
  exact ⟨qK, T₀K, recK, hbase.2.1, Q, hQ.1, hQ.2.2.1⟩

theorem not_driverResidualEstimateWithAgeAndCurvatureLowerBound_of_not_eventSlabDerivativeResidual
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hbad : ¬ DrvQSlabE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    ¬ DrvResE2_Cg F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀ :=
  fun h => hbad (qslabTel_of_E2_Cg h)

theorem last_event_lt_horizon_of_timeDerivativeDriverResidualEstimateWithAgeAndCurvatureLowerBound
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (h : truncatedDriverResidualWithScalarLowerBound F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀) :
    DrvHfinE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt := by
  intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 h8 seedTrace σ y R
    hsT has L h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨qK, T₀K, recK, hbase⟩ :=
    h A hA ind Tno
    pTo r hr h1 h2 h3 h4 aSeed haT h5 h6 h7 h8 seedTrace σ y R hsT has L h9 h10 h11 h12 h13 h14
    h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  obtain ⟨Cst, hCst⟩ := hbase.2.2.2.2.2.2
  obtain ⟨hfin, _⟩ := hCst.2.2.2.2.1
  exact hfin

theorem not_timeDerivativeDriverResidualEstimateWithAgeAndCurvatureLowerBound_of_not_last_event_lt_horizon
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {εb C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {a₀ : ℝ}
    (hbad : ¬ DrvHfinE F q Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt) :
    ¬ truncatedDriverResidualWithScalarLowerBound F q records Cg ε C1 C2 Ctime εb C1b C2b Ctimeb T₀ Qt a₀ :=
  fun h => hbad (last_event_lt_horizon_of_timeDerivativeDriverResidualEstimateWithAgeAndCurvatureLowerBound h)

theorem qslab_refuted (K : ℕ → RetainedCoreHistory.{u}) (Ctime : ℝ≥0) (s R : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (j : ∀ n, Fin (K n).eventCount)
    (hj : ∀ n, s n < (K n).time (j n).succ) (S : ℕ → ℝ)
    (hS : ∀ n (p : CutoffParameters) (rec : GeometricCutoffRecord (K n).toHistory (j n) p),
      ∃ b, (rec.static b).neck.scale ≤ S n)
    (hD : ∀ᶠ n in atTop,
      ¬ (K n).EventSlabsDerivative Ctime (S n / ((n : ℝ) + 1)) (Fin.last (K n).eventCount)) :
    ¬ ∃ (qK : ℕ → CutoffParameters) (T₀K : ℕ → ℝ)
      (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
        GeometricCutoffRecord (K n).toHistory i (qK n)),
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀K n ≤ s n - T / R n) ∧
      ∃ (Q : ℕ → ℝ),
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
        ((recordsK n i hi).static b).neck.scale) ∧
      (∀ n, (K n).EventSlabsDerivative Ctime (Q n) (Fin.last (K n).eventCount)) := by
  rintro ⟨qK, T₀K, recK, hT, Q, hsc, hsl⟩
  obtain ⟨n, hn1, hn2⟩ := ((hT 1 one_pos).and hD).exists
  have hpos : 0 < 1 / R n := div_pos one_pos (hR n)
  have hi : T₀K n ≤ (K n).time (j n).succ :=
    ((hn1.trans (sub_le_self _ hpos.le)).trans_lt (hj n)).le
  obtain ⟨b, hb⟩ := hS n (qK n) (recK n (j n) hi)
  have h1 := hsc n (j n) hi b
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmx : ((n : ℝ) + 1) * Q n ≤ ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hn0.le
  have hQ : Q n ≤ S n / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hn0]
    simpa only [mul_comm] using hmx.trans (h1.trans hb)
  exact hn2 (RetainedCoreHistory.eventSlabsDerivative_threshold_mono (hsl n) hQ)

theorem hfin_of_hevF (Kh : ℕ → ObservedHistory.{u}) (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon)
    (hevF : ∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
      (σ k : ℝ) < (Kh k).horizon) :
    ∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (Kh k).horizon :=
  fun k => (hevF k).1.trans (hevF k).2

theorem T₀K_eventually (T₀ c aSeed s R : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (h8 : ∀ k, T₀ k ≤ c k * aSeed k)
    (h16 : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, aSeed k ≤ s k - T / R k) :
    ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, T₀ k / c k ≤ s k - T / R k := fun T hT =>
  (h16 T hT).mono fun k hk => (div_le_iff₀ (hc k)).2 <|
    (h8 k).trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hk (hc k).le)

theorem guard_excludes_center {Cg R : ℝ} (hCg : 1 < Cg) (hR : 0 < R) : ¬ Cg * R ≤ R := by
  exact not_le.mpr (by simpa only [one_mul] using mul_lt_mul_of_pos_right hCg hR)

theorem eventually_div_four_mul_sq_succ_add_four_le_quarter (T : ℝ) (hT : 0 < T) :
    ∀ᶠ k : ℕ in atTop, T / (4 * ((k : ℝ) + 1) ^ 2 + 4) ≤ 1 / 4 := by
  refine Filter.eventually_atTop.2 ⟨⌈4 * T⌉₊, fun k hk => ?_⟩
  have hk' : 4 * T ≤ (k : ℝ) := (Nat.ceil_le).1 hk
  have hpos : (0 : ℝ) < 4 * ((k : ℝ) + 1) ^ 2 + 4 := by positivity
  rw [div_le_iff₀ hpos]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [sq_nonneg ((k : ℝ))]

theorem scalarPremises :
    ∃ (Tn aSeed s R L : ℕ → ℝ),
      (∀ k, aSeed k = Tn k - 1 ^ 2) ∧ (∀ k, 1 ≤ aSeed k) ∧ (∀ k, aSeed k ≤ s k) ∧
      (∀ k, s k ≤ Tn k) ∧ (∀ k : ℕ, (k : ℝ) + 1 ≤ Tn k) ∧ (∀ k, 2 * (1 : ℝ) ^ 2 < Tn k) ∧
      (∀ k, 0 < R k) ∧ (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) ∧ (∀ k : ℕ, (k : ℝ) + 1 < R k) ∧
      (∀ k, (0 : ℝ) < R k) ∧ Tendsto L atTop atTop ∧
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, aSeed k ≤ s k - T / R k) ∧
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, Tn k - 1 ^ 2 / 2 ≤ s k - T / R k) ∧
      Tendsto (fun k => R k * (s k - (Tn k - 1 ^ 2 / 2))) atTop atTop ∧
      Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop ∧
      (∀ k, Tn k - 1 ^ 2 / 2 ≤ s k - L k ^ 2 / R k) := by
  refine ⟨fun k => (k : ℝ) + 3, fun k => (k : ℝ) + 2, fun k => (k : ℝ) + 11 / 4,
    fun k => 4 * ((k : ℝ) + 1) ^ 2 + 4, fun k => (k : ℝ) + 1, ?_⟩
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have hRp : ∀ k : ℕ, (0 : ℝ) < 4 * ((k : ℝ) + 1) ^ 2 + 4 := fun k => by positivity
  have hRk : ∀ k : ℕ, (k : ℝ) + 1 < 4 * ((k : ℝ) + 1) ^ 2 + 4 := fun k => by nlinarith [hk0 k]
  refine ⟨fun k => by ring, fun k => by linarith [hk0 k], fun k => by linarith,
    fun k => by linarith, fun k => by linarith, fun k => by norm_num; linarith [hk0 k],
    hRp, fun k => (hRk k).le, hRk, hRp,
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    exact (eventually_div_four_mul_sq_succ_add_four_le_quarter T hT).mono fun k hk => by linarith
  · intro T hT
    exact (eventually_div_four_mul_sq_succ_add_four_le_quarter T hT).mono fun k hk => by norm_num; linarith
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    norm_num
    nlinarith [hk0 k]
  · refine tendsto_atTop_mono (fun k => ?_)
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 100))
    have h2 : 2 * ((k : ℝ) + 1) ≤ Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 + 4) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · intro k
    rw [show (k : ℝ) + 3 - 1 ^ 2 / 2 = (k : ℝ) + 11 / 4 - 1 / 4 by ring]
    have : ((k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) ^ 2 + 4) ≤ 1 / 4 := by
      rw [div_le_iff₀ (hRp k)]
      nlinarith
    linarith

theorem conj1_concl_fail (R S : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hfreq : ∃ᶠ k in atTop, S k ≤ M * R k) :
    ¬ ∀ C : ℝ, 0 ≤ C → ∀ᶠ k in atTop, 2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R k) < S k := by
  intro h
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually (h M hM)).exists
  have h3 : (0 : ℝ) < 3 / ((1 : ℝ) / 100) ^ 2 := by norm_num
  have hm1 := le_max_left (3 / ((1 : ℝ) / 100) ^ 2) (M * R k)
  have hm2 := le_max_right (3 / ((1 : ℝ) / 100) ^ 2) (M * R k)
  linarith

theorem recent_no_ceiling_gap :
    ∃ (R S ρ2 : ℕ → ℝ), (∀ k, 0 < ρ2 k) ∧
      (∀ N : ℝ, ∀ᶠ k in atTop, N * ρ2 k ≤ S k) ∧ (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) ∧
      ¬ ∀ C : ℝ, 0 ≤ C → ∀ᶠ k in atTop, 2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R k) < S k := by
  refine ⟨fun k => (k : ℝ) + 1, fun k => (k : ℝ) + 1, fun _ => 1, fun _ => one_pos,
    fun N => ?_, fun _ => le_rfl, ?_⟩
  · refine Filter.eventually_atTop.2 ⟨⌈N⌉₊, fun k hk => ?_⟩
    have := (Nat.ceil_le).1 hk
    linarith
  · exact conj1_concl_fail _ _ 1 zero_le_one
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun k => by simp))

theorem conj1_of_recent_ceiling (R S ρ2 : ℕ → ℝ) (K₀ : ℝ) (hK₀ : 0 ≤ K₀)
    (hρ1 : ∀ k, 1 ≤ ρ2 k) (hceil : ∀ k, R k ≤ K₀ * ρ2 k)
    (hrec : ∀ N : ℝ, ∀ᶠ k in atTop, N * ρ2 k ≤ S k) :
    ∀ C : ℝ, 0 ≤ C → ∀ᶠ k in atTop, 2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R k) < S k := by
  intro C hC
  refine (hrec (2 * (3 / ((1 : ℝ) / 100) ^ 2 + C * K₀) + 1)).mono fun k hk => ?_
  have hCR : C * R k ≤ C * K₀ * ρ2 k := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hceil k) hC
  have hρ0 : (0 : ℝ) ≤ C * K₀ := mul_nonneg hC hK₀
  have h3 : (3 / ((1 : ℝ) / 100) ^ 2) ≤ (3 / ((1 : ℝ) / 100) ^ 2) * ρ2 k := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hρ1 k) (by norm_num : (0 : ℝ) ≤ 3 / ((1 : ℝ) / 100) ^ 2)
  have hmax : max (3 / ((1 : ℝ) / 100) ^ 2) (C * R k) ≤
      (3 / ((1 : ℝ) / 100) ^ 2 + C * K₀) * ρ2 k := by
    have hρ : 0 ≤ ρ2 k := zero_le_one.trans (hρ1 k)
    refine max_le ?_ ?_
    · exact h3.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hρ0) hρ)
    · exact hCR.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / ((1 : ℝ) / 100) ^ 2)) hρ)
  nlinarith only [hk, hmax, hρ1 k]

end DifferentialGeometry.RicciFlow.Surgery.Topology
