module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedDepthExtension

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem false_of_not_good_extendAt :
    ∃ epsW : ℝ, 0 < epsW ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ epsW →
    ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u} → ε ≤ Surgery.Topology.crossingNeckAccuracy.{u} →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {C1' C2' : ℝ} {Ctime' : ℝ≥0}, C ≤ C1' → C ≤ C2' → C.toNNReal ≤ Ctime' →
      ∀ {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Ctime : ℝ≥0} {phi : ℝ → ℝ},
      (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) →
      {D θcap qcan s t : ℕ → ℝ} → {p₀ p : ℕ → Surgery.Topology.CutoffParameters} → {δb ρb : ℕ → ℝ} →
      {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} →
      {records : ∀ n i, Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n)} →
      {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
        ((H n).time (Fin.last (H n).eventCount)) (s n)} →
      {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier} →
      (hinit : ∀ n, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ (H n).toHistory)) →
      (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon) →
      (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
        (H n).initialMetric (Fin.last (H n).eventCount)) →
      (hrec : ∀ n, (H n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (records n)) →
      (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n) →
      (hpar : ∀ n : ℕ, (p₀ n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
        D n ≤ (p₀ n).modelRadius ∧ n + 2 ≤ (p₀ n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1)) →
      (hscale : ∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((records n i).static b).neck.scale) →
      (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n) →
      (hpinch : ∀ n, (H n).EventSlabsPinched phi ∧
        Perelman.PhiAlmostNonnegative (G n).flow
          (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi) →
      (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount)) →
      (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) → (hts : ∀ n, t n < s n) →
      (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n)) →
      (hqR : ∀ n, qcan n < (G n).flow.scalar (t n) (y n)) →
      (hnot : ∀ n, ¬ (H n).CapWindowPoint (records n) (Fin.last (H n).eventCount) (y n) (t n)
        (D n) (θcap n)) →
      (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop) →
      (hanchor0 : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (A / Real.sqrt ((G n).flow.scalar (t n) (y n))),
          (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (y n)) →
      (Hs : ℕ → ObservedHistory.{u}) → (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon) →
      (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) → (R : ℕ → ℝ) →
      (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory) →
      (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n))) →
      (hys : ∀ n, HEq (ys n) (y n)) → (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n)) →
      {r₀ w : ℝ} → (hr₀ : 0 < r₀) → (hw : 0 < w) →
      (hseed : ∀ᶠ n in atTop,
          ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
              ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
                (r₀ / Real.sqrt (R n)))) →
      {κ : ℝ} → (hκ : 0 < κ) → (ρnc : ℕ → ℝ) →
      (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop) →
      (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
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
                (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'') →
      {C1s C2s Cs : ℝ} →
      {qs : ℕ → ℝ} → (hqs : ∀ n, qs n ≤ Cs * R n) →
      (hwit : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
          ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (D / Real.sqrt (R n)),
          ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
          (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
          ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x,
            qs n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
            ∃ Wt : SpatialCanonicalWitness ((Hs n).stageMetric ((Hs n).activeStage v) v) ε C1s C2s
                (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)),
              Wt.capTubeHasNeckChart ε) →
      (hbcad : ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw →
          ∀ᶠ n in atTop,
          ∀ x₁ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (Dw / Real.sqrt (R n)),
          ∀ x₂ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (Dw / Real.sqrt (R n)),
          ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (v : ℝ) = ts n + σ' / R n →
          ∀ (tr₁ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
              ((Hs n).activeStage_mono hvt) x₁)
            (tr₂ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
              ((Hs n).activeStage_mono hvt) x₂),
            metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
                (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ A * R n →
            riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
                (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
                (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) →
            metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
                (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ C * R n) →
      (∀ n, ¬ (Hs n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' (ts n) (ys n)) → False := by
  obtain ⟨epsW, hepsW, hB⟩ := exists_eventually_hasSpatialCanonicalTimeControl_extendAt.{u}
  refine ⟨epsW, hepsW, fun ε hε hs hεW hεX hεN => ?_⟩
  obtain ⟨C, hC, hB'⟩ := hB ε hε hs hεW hεX hεN
  refine ⟨C, hC, fun hC1 hC2 hCt => ?_⟩
  intro P₀ g₀ Ctime phi hphi D θcap qcan s t p₀ p δb ρb H records G y hinit hend hGi hrec hqcan
    hpar hscale hθcap hpinch hslab hat hts hderG hqR hnot hRt hanchor0 Hs ts ys R hHs hts' hys hRn
    r₀ w hr₀ hw hseed κ hκ ρnc hradii hkappa C1s C2s Cs qs hqs hwit hbcad hsel
  obtain ⟨σ, hσ, ψ, hψ, hev⟩ := hB' hphi hinit hend hGi hrec hqcan hpar hscale hθcap hpinch hslab
    hat hts hderG hqR hnot hRt hanchor0 Hs ts ys R hHs hts' hys hRn hr₀ hw hseed hκ ρnc hradii
    hkappa hqs hwit hbcad
  exact false_of_not_good_of_eventually_good hC1 hC2 hCt Hs ts ys hsel
    ⟨σ ∘ ψ, hσ.comp hψ, hev⟩



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
