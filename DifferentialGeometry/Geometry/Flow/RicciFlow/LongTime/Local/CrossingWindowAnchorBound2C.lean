module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CrossingWindowAnchorBoundBlockC
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CrossingWindowAnchorBoundBlock
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TracedRegionLocalLimitDepthSchedule
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open Perelman.CanonicalNeighborhood

private local instance opensSigmaCompactAnchor_bC {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Y] [SigmaCompactSpace Y] (U : TopologicalSpace.Opens Y) :
    SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [local instance] DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_subseq_windowAnchorBound_of_depthExtendable_bcadC
    (Hs : ℕ → EventData.ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) {σ : ℕ → ℕ} (hσ : StrictMono σ) {Tstar : ℝ}
    (hT : 0 < Tstar)
    (hext : ∀ T : ℝ, 0 < T → T < Tstar → EventData.ObservedHistory.DepthExtendable Hs ts ys R σ T)
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
            ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
            (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (r₀ / Real.sqrt (R n))))
    {κ : ℝ} (hκ : 0 < κ) (ρnc : ℕ → ℝ)
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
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
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'')
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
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
    {ε : ℝ} (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) {C1s C2s Cs : ℝ}
    {qs : ℕ → ℝ} (hqs : ∀ n, qs n ≤ Cs * R n)
    (hwitC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T K : ℝ, 0 < D → 0 < T → 0 ≤ K →
        (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * D / Real.sqrt (R n))
          (T / R n) (K * R n)) → ∀ᶠ n in map φ atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          qs n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
          ∃ Wt : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Hs n).stageMetric ((Hs n).activeStage v) v) ε C1s C2s
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)),
            Wt.capTubeHasNeckChart ε)
    {Ctime : ℝ≥0} {Cq : ℝ} {qcan : ℕ → ℝ} (hqcan : ∀ n, qcan n ≤ Cq * R n)
    (hderivC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T K : ℝ, 0 < D → 0 < T → 0 ≤ K →
        (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * D / Real.sqrt (R n))
          (T / R n) (K * R n)) → ∀ᶠ n in map φ atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          qcan n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
          |derivWithin (fun v' => metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v')
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
            (Iic (v : ℝ)) v| ≤
            Ctime * metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ^ 2)
    (hbcadC : ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ →
        ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw → ∀ T K : ℝ, -σ' < T → 0 ≤ K →
        (∀ᶠ n in map φ atTop, (Hs n).isTracedRegion (ts n) (ys n) (2 * Dw / Real.sqrt (R n))
          (T / R n) (K * R n)) →
        ∀ᶠ n in map φ atTop,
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
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ C * R n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((Hs (σ (ψ i))).stageMetric
          ((Hs (σ (ψ i))).activeStage (ts (σ (ψ i)))) (ts (σ (ψ i)))) (ys (σ (ψ i)))
          (A / Real.sqrt (R (σ (ψ i)))),
      ∀ (w : Icc (0 : ℝ) (Hs (σ (ψ i))).horizon),
        (w : ℝ) = ts (σ (ψ i)) - T' / R (σ (ψ i)) →
      ∀ (hwt : w ≤ ts (σ (ψ i)))
        (Bt : Surgery.Topology.BackwardPointTrace (Hs (σ (ψ i))) ((Hs (σ (ψ i))).activeStage w)
          ((Hs (σ (ψ i))).activeStage (ts (σ (ψ i))))
          ((Hs (σ (ψ i))).activeStage_mono hwt) x),
        metricScalarAt ((Hs (σ (ψ i))).stageMetric ((Hs (σ (ψ i))).activeStage w) w)
          (Bt.point ((Hs (σ (ψ i))).activeStage w) le_rfl
            ((Hs (σ (ψ i))).activeStage_mono hwt)) ≤
          M * R (σ (ψ i)) := by
  have hRσ : Tendsto (fun m => R (σ m)) atTop atTop := hRlim.comp hσ.tendsto_atTop
  have hRpos : ∀ m, 0 < R (σ m) := fun m => hR (σ m)
  obtain ⟨hτs0, hτsT, hc0, hcτ, hcmono, hcex⟩ := Surgery.Topology.depth_schedule_pos_monotone_cofinal hT
  have hcT' : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) *
      (Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) < Tstar := fun k => (hcτ k).trans (hτsT k)
  have hcT : ∀ s ∈ Ioc (-Tstar) 0, ∃ k : ℕ, -(((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) *
      (Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) < s := fun s hs =>
    (hcex (-s) (by linarith [hs.1])).imp fun _ hk => by linarith
  obtain ⟨W, h, hblock, hlip, -, hlow, hpinchW, hncW, f, hf, P, F, ⟨Cd, hcan⟩, hPc, hconn,
      hballF, V, N, hV, hVF, φ, hφ, hφF, Gloc, hG0, hGsol, hGcompat, ψ₁, hψ₁, hconv⟩ :=
    EventData.ObservedHistory.exists_local_pointed_flow_limits_of_depth_schedule
      (fun m => Hs (σ m)) (fun m => ts (σ m)) (fun m => ys (σ m)) (fun m => R (σ m)) hRpos hRσ
      (fun k => Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) hτs0
      (fun k => hext _ (hτs0 k) (hτsT k) _ (by positivity))
      hr₀ hw (hσ.tendsto_atTop.eventually hseed) hκ (fun m => ρnc (σ m))
      (fun D T hD hT => hσ.tendsto_atTop.eventually (hkappa D T hD hT)) hPhi
      (fun D T hD hT => hσ.tendsto_atTop.eventually (hpinch D T hD hT))
  let _ : ConnectedSpace P.M := hconn
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  obtain ⟨Gl, hGlsol, hGlres⟩ :=
    exists_openClosed_solution_of_compatible_open_cover_of_depth_schedule hT V hVmono hVcover
      Gloc hGsol hGcompat
  have hGl0 : Gl 0 = P.metric := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    obtain ⟨k, hk⟩ := hVcover x
    have heq := (hGlres k 0 ⟨by linarith [hc0 k], le_rfl⟩).trans (hG0 k)
    exact congrArg (fun q : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (V k) => q.inner ⟨x, hk⟩ v w) heq
  have hconvG : ∀ k (K' : Set (V k)), IsCompact K' → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ₁ i,
        ∀ s ∈ Icc (-(((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) *
          (Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)))) 0,
        metricDerivNormSupOn K' p
          (localPullMetric (h k (f (ψ₁ i)) s) (φ k (ψ₁ i) hi) (hφ k (ψ₁ i) hi))
          ((Gl s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
    intro k K' hK' p η hη
    obtain ⟨j₀, hj₀⟩ := hconv k K' hK' p η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', hb⟩ := hj₀ i hi
    refine ⟨hi', fun s hs => ?_⟩
    rw [hGlres k s hs]
    exact hb s hs
  have hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-(Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) 0
          (neg_nonpos.mpr (hτs0 k).le)) := fun k => (hblock k).mono fun _ hn => hn.2.1
  let E' : ℕ → Set ℝ := fun m => Iic 0 ∩
    ({s | (ts (σ m) : ℝ) ≤ (ts (σ m) : ℝ) + s / R (σ m)} ∪
      {s | ∃ i, (ts (σ m) : ℝ) + s / R (σ m) = (Hs (σ m)).time i})
  have hEs : ∀ m s, s ≤ 0 → s ∉ E' m →
      (ts (σ m) : ℝ) + s / R (σ m) < ts (σ m) ∧
        ∀ i, (ts (σ m) : ℝ) + s / R (σ m) ≠ (Hs (σ m)).time i := by
    intro m s hs hsE
    simp only [E', mem_inter_iff, mem_Iic, mem_union, mem_ofPred_eq, not_and, not_or,
      not_exists] at hsE
    obtain ⟨h1, h2⟩ := hsE hs
    exact ⟨not_le.mp h1, h2⟩
  have hE' : ∀ m, (E' m \ Icc (-(0 : ℝ)) 0).Finite := by
    intro m
    refine (Set.finite_range fun i : Fin ((Hs (σ m)).eventCount + 1) =>
      R (σ m) * ((Hs (σ m)).time i - ts (σ m))).subset ?_
    rintro s ⟨⟨hs0, hs⟩, hsI⟩
    have hs0 : s ≤ 0 := hs0
    have hRm := hRpos m
    rcases hs with hs | ⟨i, hi⟩
    · refine absurd ⟨?_, hs0⟩ hsI
      have hs' : (ts (σ m) : ℝ) ≤ (ts (σ m) : ℝ) + s / R (σ m) := hs
      have hsR : 0 ≤ s / R (σ m) := by linarith
      have hsn : 0 ≤ s := by
        by_contra hneg
        have := div_neg_of_neg_of_pos (not_le.mp hneg) hRm
        linarith
      linarith
    · refine ⟨i, ?_⟩
      have hi' : (ts (σ m) : ℝ) + s / R (σ m) = (Hs (σ m)).time i := hi
      have : s / R (σ m) = (Hs (σ m)).time i - ts (σ m) := by
        linarith
      change R (σ m) * ((Hs (σ m)).time i - ts (σ m)) = s
      rw [← this, mul_div_assoc']
      exact mul_div_cancel_left₀ s hRm.ne'
  obtain ⟨D, hD, hL1⟩ := EventData.ObservedHistory.exists_eventually_neckAlternatives_or_isCompact_of_survivor_blocks_of_depth_schedule.{u}
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 1 (max (2 * |C1s|) C2s) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ le_max_left _ _
  have hC0 : max (2 * |C1s|) C2s ≤ C := hC ▸ le_max_right _ _
  obtain ⟨qW, hqW⟩ : ∃ qW : ℝ,
      qW = max Cs ((Real.exp 1 * (C + (D + 2 * ε⁻¹) * Real.sqrt C)) ^ 2) := ⟨_, rfl⟩
  have hqWsq : (Real.exp 1 * (C + (D + 2 * ε⁻¹) * Real.sqrt C)) ^ 2 ≤ qW :=
    hqW ▸ le_max_right _ _
  have hqWs : Cs ≤ qW := hqW ▸ le_max_left _ _
  have hqs' : ∀ m, qs (σ m) ≤ R (σ m) * qW := fun m =>
    (hqs (σ m)).trans ((mul_le_mul_of_nonneg_right hqWs (hRpos m).le).trans_eq (mul_comm _ _))
  have hW := hL1 (Hs := fun m => Hs (σ m)) (ts := fun m => ts (σ m)) (ys := fun m => ys (σ m))
    (hR := hRpos) (W := W) (h := h)
    (c := fun k => ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) *
      (Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) hτs0 (fun k => (hcτ k).le)
    (fun k => (hblock k).mono fun _ hn => hn.1) (fun k => (hblock k).mono fun _ hn => hn.2.2.1)
    (fun k => (hblock k).mono fun _ hn => hn.2.2.2.1) hlow (qs := fun m => qs (σ m)) (E := E')
    hε hC1 hC0 hqs' hqWsq
    (fun k => by
      obtain ⟨K, hK, htrK⟩ := hext _ (hτs0 k) (hτsT k) (2 * ((k + 3 : ℕ) : ℝ)) (by positivity)
      exact Filter.eventually_map.mp (hwitC σ hσ ((k + 3 : ℕ) : ℝ)
        (Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) K (by positivity) (hτs0 k) hK
        (Filter.eventually_map.mpr htrK))) hEs
  have hderivB := EventData.ObservedHistory.eventually_abs_derivWithin_scalar_le_of_survivor_map_depth_schedule
    (Hs := fun m => Hs (σ m)) (ts := fun m => ts (σ m)) (ys := fun m => ys (σ m))
    (hR := hRpos) (W := W) (h := h) (τ := (fun k => Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)))
    (fun k => (hblock k).mono fun _ hn => hn.1) (fun k => (hblock k).mono fun _ hn => hn.2.2.2.1)
    (E := E') (Ct := (Ctime : ℝ)) (qD := Cq) (NNReal.coe_nonneg _)
    (qst := fun m => qcan (σ m)) (fun m => (hqcan (σ m)).trans_eq (mul_comm _ _))
    (fun k => by
      obtain ⟨K, hK, htrK⟩ := hext _ (hτs0 k) (hτsT k) (2 * ((k + 3 : ℕ) : ℝ)) (by positivity)
      exact Filter.eventually_map.mp (hderivC σ hσ ((k + 3 : ℕ) : ℝ)
        (Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) K (by positivity) (hτs0 k) hK
        (Filter.eventually_map.mpr htrK)))
    (fun m s hs hsE => (hEs m s hs hsE).2)
  have happrox := EventData.ObservedHistory.survivor_blocks_scalar_le_at_distance_block
    (Hs := fun m => Hs (σ m)) (ts := fun m => ts (σ m)) (ys := fun m => ys (σ m))
    (hR := hRpos) (W := W) (h := h) (τ := (fun k => Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)))
    (fun k => (hblock k).mono fun _ hn => hn.1) (fun k => (hblock k).mono fun _ hn => hn.2.2.2.1)
    (c := fun k => ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) *
      (Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) (fun k => (hcτ k).le)
    (fun A Dd hA hDd => (hbcadC A Dd hA hDd).imp fun _ hC' k s hs hs0 => by
      obtain ⟨K, hK, htrK⟩ := hext _ (hτs0 k) (hτsT k) (2 * ((k + 3 : ℕ) : ℝ)) (by positivity)
      exact Filter.eventually_map.mp (hC' σ hσ s hs0 ((k + 3 : ℕ) : ℝ) (by positivity)
        (Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) K (by linarith [hs.1, hcτ k]) hK
        (Filter.eventually_map.mpr htrK)))
  have hradiiσ : Tendsto (fun m => ρnc (σ m) * Real.sqrt (R (σ m))) atTop atTop :=
    hradii.comp hσ.tendsto_atTop
  obtain ⟨C₀, hC₀⟩ := Surgery.Topology.exists_uniform_scalar_bound_of_local_flow_limit_on_window hf F Cd hcan hPc
    hconn hV hVF hφF
    (fun k => by
      filter_upwards [hf.tendsto_atTop.eventually (hblock k),
        hballF ((k + 3 : ℕ) : ℝ) (by positivity)] with j hj hb x hx
      have hx' : x ∈ (W k (f j) : Set _) := hx
      rw [hj.1] at hx'
      exact hb (show riemannianEDistOf _ _ _ ≤ _ from le_of_lt hx'))
    hT hτs0 hcτ hcmono hcT hGl0 hGlsol hψ₁ hconvG hsol hRσ hPhi
    (fun k => (hpinchW k).mono fun _ hn s hs x => hn s ⟨by linarith [hs.1, hcτ k], hs.2⟩ x)
    hlip (ζ := fun _ => (0 : ℝ)) tendsto_const_nhds hE' hεX hC1
    (by positivity : (0 : ℝ) < κ / 250) hW hderivB
    (fun hcomplete =>
      Surgery.Topology.parabolicallyKappaNoncollapsedBelowScale_of_local_flow_limit_on_openClosed
        hT (fun k => Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))
        (fun k => ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) *
          (Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) hc0 hcτ hcT' hcmono hcex hsol hκ
        hradiiσ hncW hf F hVmono hVcover hVF φ hφ hφF hGlsol hcomplete hψ₁ hconvG 1 one_pos)
    happrox
  refine ⟨fun i => f (ψ₁ i), hf.comp hψ₁, max C₀ 0 + 1, by positivity,
    fun T' hT' hT'T A hA => ?_⟩
  exact EventData.ObservedHistory.eventually_scalar_backwardPointTrace_le_of_window_limit
    (Hs := fun m => Hs (σ m)) (ts := fun m => ts (σ m)) (ys := fun m => ys (σ m))
    (hR := hRpos) (W := W) (h := h) (τ := (fun k => Tstar * ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)))
    (fun k => (hblock k).mono fun _ hn => hn.2.2.2.1) hf F Cd hcan hPc hV hφF
    (fun k => (hcτ k).le) hcmono hcT hψ₁ hconvG hC₀ hT' hT'T hA

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime.Local
