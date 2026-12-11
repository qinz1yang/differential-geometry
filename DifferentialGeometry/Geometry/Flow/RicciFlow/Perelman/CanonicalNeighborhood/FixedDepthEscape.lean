module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedRescaledLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PointedWindowedSegment
public import DifferentialGeometry.Geometry.Neck.PuncturedConeEnd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.ConeExclusion
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_terminal_rescaled_local_backward_limit_of_pos_depth_scale_lower_bounds {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ X : Compactness.Foundations.FlowSequence.{u}, ∀ depth scale : ℕ → ℝ,
      ∀ H0 S0 : ℝ, 0 < H0 → 0 < S0 →
      (∀ i, H0 ≤ depth i) → (∀ i, S0 ≤ scale i) →
      (∀ i, (X.interval i).carrier = Icc (-(2 * depth i)) 0) →
      (∀ i, (X.interval i).regular = Ioo (-(2 * depth i)) 0) →
      (∀ i, ConnectedSpace (X.term i).M) →
      ∀ orientation : ∀ i, TangentOrientationSection (X.term i).M,
      (∀ i t, t ∈ (X.interval i).carrier → MetricComplete ((X.term i).atTime t)) →
      (∀ i, ∃ C : ℝ, PointedFlowRmNormSqBounded (X.term i) C) →
      (∀ i, ParabolicallyKappaNoncollapsedBelowScale (X.term i).S (X.interval i)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa) (Real.sqrt (scale i) * sigma)) →
      (∀ i, PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
        (DifferentialGeometry.Analysis.rescalePinchingFunction (scale i) Phi)) →
      (∀ i t, t ∈ Icc (-depth i) 0 → ∀ x,
        2 ≤ (X.term i).S.scalar t x → OrientedWitness (X.term i).S (X.interval i) (orientation i) eps kappa x t) →
      ∀ f : ℕ → ℕ,
      ∀ L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∀ maps : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) L f,
      ∀ conv : Convergence.MetricConvergenceData maps,
      (∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) →
      ∀ W : TopologicalSpace.Opens L.M, ∀ x : ℕ → W,
      ∀ R : ℝ, 0 < R →
      (∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M)) →
      Tendsto (fun n => metricScalarAt L.metric (x n : L.M)) atTop atTop →
      (∀ n, IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
        (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M))))) →
      ∃ j k : ℕ → ℕ, StrictMono j ∧ StrictMono k ∧
      ∃ hq : ∀ n, 1 ≤ (X.term (f (k n))).S.scalar 0
        (maps.partialDiffeomorph (k n) (x (j n) : L.M)),
      let q := fun n => (X.term (f (k n))).S.scalar 0
        (maps.partialDiffeomorph (k n) (x (j n) : L.M))
      let H := fun n => scaleMetric (q n) (lt_of_lt_of_le zero_lt_one (hq n))
        (L.metric.restrictOpen W)
      Tendsto (fun n => q n / metricScalarAt L.metric (x (j n) : L.M)) atTop (𝓝 1) ∧
      ∃ P : PointedRiemannianManifold.{0, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∃ hpath : PathConnectedSpace P.M,
      ∃ tau : ℝ, ∃ htau : 0 < tau,
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M),
      ∃ C : ℕ → PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M W ∞,
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-tau) 0 (by linarith)) ∧ S.metric 0 = P.metric ∧
        (∀ t ∈ Icc (-tau) 0, SecLower (S.metric t) 0 univ) ∧
        metricScalarAt P.metric P.basepoint = 1 ∧
        (∀ n, C n P.basepoint = x (j n)) ∧
        ∃ r : ℝ, 0 < r ∧ IsCompact (riemannianClosedBallOf P.metric P.basepoint r) ∧
          (∀ᶠ n in atTop, riemannianClosedBallOf P.metric P.basepoint r ⊆ (C n).source ∧
            riemannianClosedBallOf (H n) (x (j n)) (r / 4) ⊆
              (C n) '' riemannianClosedBallOf P.metric P.basepoint r) ∧
          ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
            ∀ a ∈ riemannianClosedBallOf P.metric P.basepoint r,
              ∀ b ∈ riemannianClosedBallOf P.metric P.basepoint r,
                |DifferentialGeometry.Geometry.Neck.metricDistance (H n) (C n a) (C n b) - DifferentialGeometry.Geometry.Neck.metricDistance P.metric a b| < eta := by
  obtain ⟨epsStar, hepsStar, hflow⟩ := exists_local_backward_limit_with_end_comparison.{u, u} hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X depth scale H0 S0 hH0 hS0 hdepth hscale
    hcarrier hregular hconnected orientation hcomplete hsource hnoncollapse hpinching hgood
    f L maps conv hcanonical W x R hR hQ hQlim hcompact
  obtain ⟨k, hk, hq, hratio, hcmp⟩ := Convergence.exists_scalar_rescaled_source_comparison
    (X.atTime 0) f L maps conv hcanonical W x hR hQ hcompact
  let q := fun n => (X.term (f (k n))).S.scalar 0 (maps.partialDiffeomorph (k n) (x n : L.M))
  have hq1 (n) : 1 ≤ q n := hq n
  have hratio' : Tendsto (fun n => q n / metricScalarAt L.metric (x n : L.M)) atTop (𝓝 1) := hratio
  have hqInf : Tendsto q atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hQlim.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hratio'.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    have hp : 0 < metricScalarAt L.metric (x n : L.M) := zero_lt_two.trans_le (hQ n)
    have hh := (lt_div_iff₀ hp).mp hn
    linarith only [hh]
  let X' := X.reindex (f ∘ k)
  let centers : ∀ n, (X'.term n).M := fun n => maps.partialDiffeomorph (k n) (x n : L.M)
  obtain ⟨ell, hell, hpos, hzero, Y, hY, _, _⟩ :=
    X'.exists_normalized_terminalCurvatureRescale_of_pos_lower_bounds
      (depth ∘ f ∘ k) (scale ∘ f ∘ k) hH0 hS0
      (fun n => hdepth (f (k n))) (fun n => hscale (f (k n)))
      (fun n => hcarrier (f (k n))) (fun n => hregular (f (k n)))
      (fun n => hconnected (f (k n))) (fun n => orientation (f (k n)))
      (fun n => hcomplete (f (k n))) (fun n => hsource (f (k n)))
      (fun n => hnoncollapse (f (k n))) (fun n => hpinching (f (k n)))
      (fun n => hgood (f (k n))) centers hqInf
  let Z := (X'.reindex ell).terminalCurvatureRescale (fun n => centers (ell n)) hpos hzero
  have hYZ : Y.toFlowSequence = Z := hY
  have hflowY := hflow eps heps hle sigma hsigma Phi hPhi Y
  rw [hYZ] at hflowY
  let H := fun n => scaleMetric (q (ell n)) (zero_lt_one.trans_le (hq1 (ell n)))
    (L.metric.restrictOpen W)
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) W ⟨x 0⟩
  let B : ∀ n, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (Z.term n).M ∞ :=
    fun n => inc.trans (maps.partialDiffeomorph (k (ell n)))
  have hZmetric (n) : (Z.term n).S.metric 0 =
      scaleMetric (q (ell n)) (zero_lt_one.trans_le (hq1 (ell n)))
        ((X.term (f (k (ell n)))).S.metric 0) := by
    change scaleMetric (q (ell n)) (zero_lt_one.trans_le (hq1 (ell n)))
      ((X.term (f (k (ell n)))).S.metric (parabolicTime 0 (q (ell n)) 0)) = _
    simp only [parabolicTime, zero_div, add_zero]
  have hBbase (n) : B n (x (ell n)) = (Z.term n).basepoint := rfl
  have hBsource (n) : riemannianClosedBallOf (H n) (x (ell n)) R ⊆ (B n).source :=
    (hcmp (ell n)).2.1
  have hBcapture (n) : riemannianClosedBallOf ((Z.term n).S.metric 0)
      (Z.term n).basepoint (R / 4) ⊆ (B n) '' riemannianClosedBallOf (H n) (x (ell n)) R := by
    rw [hZmetric]
    exact (hcmp (ell n)).2.2.2.1
  have hBconv : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (H n) (x (ell n)) R, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (1 - eta) * (H n).inner y v v ≤ ((Z.term n).S.metric 0).inner (B n y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B n) y v) ∧
        ((Z.term n).S.metric 0).inner (B n y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B n) y v) ≤
            (1 + eta) * (H n).inner y v v := by
    intro eta heta
    have hlim : Tendsto (fun n : ℕ => 1 / ((ell n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).comp hell.tendsto_atTop
    filter_upwards [hlim.eventually (eventually_lt_nhds heta)] with n hn
    intro y hy v
    rw [hZmetric]
    have hh := (hcmp (ell n)).2.2.1 y hy v
    have hg := metric_inner_self_nonneg (H n) y v
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [hn] : 1 - eta ≤ 1 - 1 / ((ell n : ℝ) + 2)) hg).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hn] : 1 + 1 / ((ell n : ℝ) + 2) ≤ 1 + eta) hg)⟩
  obtain ⟨j, hj, P, hpath, tau, htau, S, C, hS, hterminal, hsec, hscalar, hbase, r, hr,
    hK, hcapture, hdist⟩ := hflowY W H (fun n => x (ell n)) B R hR hBsource hBbase hBcapture hBconv
  refine ⟨ell ∘ j, k ∘ ell ∘ j, hell.comp hj, hk.comp (hell.comp hj),
    fun n => hq1 (ell (j n)), ?_⟩
  exact ⟨hratio'.comp (hell.comp hj).tendsto_atTop, P, hpath, tau, htau, S, C, hS, hterminal,
    hsec, hscalar, hbase, r, hr, hK, hcapture, hdist⟩

theorem exists_local_backward_limit_on_end_of_pos_depth_scale_lower_bounds {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ X : Compactness.Foundations.FlowSequence.{u}, ∀ depth scale : ℕ → ℝ,
      ∀ H0 S0 : ℝ, 0 < H0 → 0 < S0 →
      (∀ i, H0 ≤ depth i) → (∀ i, S0 ≤ scale i) →
      (∀ i, (X.interval i).carrier = Icc (-(2 * depth i)) 0) →
      (∀ i, (X.interval i).regular = Ioo (-(2 * depth i)) 0) →
      (∀ i, ConnectedSpace (X.term i).M) →
      ∀ orientation : ∀ i, TangentOrientationSection (X.term i).M,
      (∀ i t, t ∈ (X.interval i).carrier → MetricComplete ((X.term i).atTime t)) →
      (∀ i, ∃ C : ℝ, PointedFlowRmNormSqBounded (X.term i) C) →
      (∀ i, ParabolicallyKappaNoncollapsedBelowScale (X.term i).S (X.interval i)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa) (Real.sqrt (scale i) * sigma)) →
      (∀ i, PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
        (DifferentialGeometry.Analysis.rescalePinchingFunction (scale i) Phi)) →
      (∀ i t, t ∈ Icc (-depth i) 0 → ∀ x,
        2 ≤ (X.term i).S.scalar t x → OrientedWitness (X.term i).S (X.interval i) (orientation i) eps kappa x t) →
      ∀ f : ℕ → ℕ,
      ∀ L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∀ maps : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) L f,
      ∀ conv : Convergence.MetricConvergenceData maps,
      (∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) →
      ∀ W : TopologicalSpace.Opens L.M, ∀ hW : PathConnectedSpace W,
      let _ : PathConnectedSpace W := hW
      let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
      let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
      ∀ q0 : UniformSpace.Completion W, ∀ d : ℝ, 0 < d →
        IsCompact (Metric.closedBall q0 d) →
        Metric.closedBall q0 d ⊆ insert q0 (range (fun x : W => (x : UniformSpace.Completion W))) →
      ∀ x : ℕ → W, Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 q0) →
        Tendsto (fun n => metricScalarAt L.metric (x n : L.M)) atTop atTop →
      ∀ c : ℝ, 0 < c →
        (∀ᶠ n in atTop, c ≤ metricScalarAt L.metric (x n : L.M) *
          dist (x n : UniformSpace.Completion W) q0 ^ 2) →
      ∃ j k : ℕ → ℕ, StrictMono j ∧ StrictMono k ∧
      ∃ hq : ∀ n, 1 ≤ (X.term (f (k n))).S.scalar 0
        (maps.partialDiffeomorph (k n) (x (j n) : L.M)),
      let q := fun n => (X.term (f (k n))).S.scalar 0
        (maps.partialDiffeomorph (k n) (x (j n) : L.M))
      let H := fun n => scaleMetric (q n) (lt_of_lt_of_le zero_lt_one (hq n))
        (L.metric.restrictOpen W)
      Tendsto (fun n => q n / metricScalarAt L.metric (x (j n) : L.M)) atTop (𝓝 1) ∧
      ∃ P : PointedRiemannianManifold.{0, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∃ hpath : PathConnectedSpace P.M,
      ∃ tau : ℝ, ∃ htau : 0 < tau,
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M),
      ∃ C : ℕ → PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M W ∞,
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-tau) 0 (by linarith)) ∧ S.metric 0 = P.metric ∧
        (∀ t ∈ Icc (-tau) 0, SecLower (S.metric t) 0 univ) ∧
        metricScalarAt P.metric P.basepoint = 1 ∧
        (∀ n, C n P.basepoint = x (j n)) ∧
        ∃ r : ℝ, 0 < r ∧ IsCompact (riemannianClosedBallOf P.metric P.basepoint r) ∧
          (∀ᶠ n in atTop, riemannianClosedBallOf P.metric P.basepoint r ⊆ (C n).source ∧
            riemannianClosedBallOf (H n) (x (j n)) (r / 4) ⊆
              (C n) '' riemannianClosedBallOf P.metric P.basepoint r) ∧
          ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
            ∀ a ∈ riemannianClosedBallOf P.metric P.basepoint r,
              ∀ b ∈ riemannianClosedBallOf P.metric P.basepoint r,
                |DifferentialGeometry.Geometry.Neck.metricDistance (H n) (C n a) (C n b) - DifferentialGeometry.Geometry.Neck.metricDistance P.metric a b| < eta := by
  obtain ⟨epsStar, hepsStar, hflow⟩ :=
    exists_terminal_rescaled_local_backward_limit_of_pos_depth_scale_lower_bounds.{u} hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X depth scale H0 S0 hH0 hS0 hdepth hscale
    hcarrier hregular hconnected orientation hcomplete hsource hnoncollapse hpinching hgood
    f L maps conv hcanonical W hW
  let _ : PathConnectedSpace W := hW
  dsimp only
  let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
  let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
  intro q0 d hd hKd hcover x hx hQ c hc hquant
  let R := Real.sqrt c / 16
  have hR : 0 < R := div_pos (Real.sqrt_pos.mpr hc) (by norm_num)
  have hsmall : (2 * (4 * R)) ^ 2 < c := by
    dsimp only [R]
    nlinarith [Real.sq_sqrt hc.le]
  have hballs := UniformSpace.Completion.coe_isometry.eventually_isCompact_scaled_closedBall
    hd hKd hcover hx (show 0 < 4 * R by positivity)
    (hquant.mono fun _ hn => hsmall.trans_le hn)
  have hcpt : ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
        (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M)))) := by
    filter_upwards [hballs] with n hn
    have heq : riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
        (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M))) =
        Metric.closedBall (x n) (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M))) := by
      ext y
      change riemannianEDistOf (L.metric.restrictOpen W) (x n) y ≤ ENNReal.ofReal _ ↔ dist y (x n) ≤ _
      have hmetric : edist (x n) y = riemannianEDistOf (L.metric.restrictOpen W) (x n) y := rfl
      rw [← hmetric, edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity), dist_comm]
    exact heq.symm ▸ hn.2.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcpt.and (hQ.eventually_ge_atTop 2))
  let x' := fun n => x (n + N)
  have hshift : StrictMono (fun n : ℕ => n + N) := fun _ _ hij => Nat.add_lt_add_right hij N
  obtain ⟨j, k, hj, hk, hq, hratio, P, hpath, tau, htau, S, C, hS, hterminal, hsec,
    hscalar, hbase, r, hr, hK, hcapture, hdist⟩ :=
    hflow eps heps hle sigma hsigma Phi hPhi X depth scale H0 S0 hH0 hS0 hdepth hscale
      hcarrier hregular hconnected orientation hcomplete hsource hnoncollapse hpinching hgood
      f L maps conv hcanonical W x' R hR (fun n => (hN (n + N) (by omega)).2)
      (hQ.comp hshift.tendsto_atTop) (fun n => (hN (n + N) (by omega)).1)
  refine ⟨fun n => j n + N, k, hshift.comp hj, hk, hq, ?_⟩
  dsimp only
  exact ⟨hratio, P, hpath, tau, htau, S, C, hS, hterminal, hsec, hscalar,
    hbase, r, hr, hK, hcapture, hdist⟩

theorem end_cone_exclusion_of_pos_depth_scale_lower_bounds {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ X : Compactness.Foundations.FlowSequence.{u}, ∀ depth scale : ℕ → ℝ,
      ∀ H0 S0 : ℝ, 0 < H0 → 0 < S0 →
      (∀ i, H0 ≤ depth i) → (∀ i, S0 ≤ scale i) →
      (∀ i, (X.interval i).carrier = Icc (-(2 * depth i)) 0) →
      (∀ i, (X.interval i).regular = Ioo (-(2 * depth i)) 0) →
      (∀ i, ConnectedSpace (X.term i).M) →
      ∀ orientation : ∀ i, TangentOrientationSection (X.term i).M,
      (∀ i t, t ∈ (X.interval i).carrier → MetricComplete ((X.term i).atTime t)) →
      (∀ i, ∃ C : ℝ, PointedFlowRmNormSqBounded (X.term i) C) →
      (∀ i, ParabolicallyKappaNoncollapsedBelowScale (X.term i).S (X.interval i)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa) (Real.sqrt (scale i) * sigma)) →
      (∀ i, PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
        (DifferentialGeometry.Analysis.rescalePinchingFunction (scale i) Phi)) →
      (∀ i t, t ∈ Icc (-depth i) 0 → ∀ x,
        2 ≤ (X.term i).S.scalar t x → OrientedWitness (X.term i).S (X.interval i) (orientation i) eps kappa x t) →
      ∀ f : ℕ → ℕ,
      ∀ L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∀ maps : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) L f,
      ∀ conv : Convergence.MetricConvergenceData maps,
      (∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) →
      ∀ W : TopologicalSpace.Opens L.M, ∀ hW : PathConnectedSpace W,
      let _ : PathConnectedSpace W := hW
      let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
      let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
      ∀ q0 : UniformSpace.Completion W, ∀ d : ℝ, 0 < d →
        IsCompact (Metric.closedBall q0 d) →
        Metric.closedBall q0 d ⊆ insert q0 (range (fun x : W => (x : UniformSpace.Completion W))) →
      ∀ x : ℕ → W, Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 q0) →
        Tendsto (fun n => metricScalarAt L.metric (x n : L.M)) atTop atTop →
      ∀ c : ℝ, 0 < c →
        (∀ᶠ n in atTop, c ≤ metricScalarAt L.metric (x n : L.M) *
          dist (x n : UniformSpace.Completion W) q0 ^ 2) →
      (∃ B : ℝ, ∀ᶠ n in atTop, metricScalarAt L.metric (x n : L.M) *
        dist (x n : UniformSpace.Completion W) q0 ^ 2 ≤ B) →
      Nonempty (DifferentialGeometry.Toponogov.PuncturedConeApproximation q0 d) → False := by
  obtain ⟨epsStar, hepsStar, hproduce⟩ :=
    exists_local_backward_limit_on_end_of_pos_depth_scale_lower_bounds.{u} hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X depth scale H0 S0 hH0 hS0 hdepth hscale
    hcarrier hregular hconnected orientation hcomplete hsource hnoncollapse hpinching hgood
    f L maps conv hcanonical W hW
  let _ : PathConnectedSpace W := hW
  dsimp only
  let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
  let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
  intro q0 d hd hKd hcover x hx hQ c hc hlower hupper hcone
  obtain ⟨j, k, hj, _, hq, hratio, P, hpath, tau, htau, S, C, hS, hterminal,
    hsec, hscalar, hbase, r, hr, hK, hcapture, hdist⟩ :=
    hproduce eps heps hle sigma hsigma Phi hPhi X depth scale H0 S0 hH0 hS0
      hdepth hscale hcarrier hregular hconnected orientation hcomplete hsource
      hnoncollapse hpinching hgood f L maps conv hcanonical W hW
      q0 d hd hKd hcover x hx hQ c hc hlower
  let A := fun n => (X.term (f (k n))).S.scalar 0
    (maps.partialDiffeomorph (k n) (x (j n) : L.M))
  have hA (n : ℕ) : 0 < A n := lt_of_lt_of_le zero_lt_one (hq n)
  exact Compactness.rescaled_end_cone_exclusion (L.metric.restrictOpen W) (fun _ _ => rfl)
    hcone.some x j hj A hA (fun n => metricScalarAt L.metric (x n : L.M))
    hQ hratio hc hlower hupper P hpath tau htau S (fun n y => C n y) hS hterminal
    hsec (by rw [hscalar]; norm_num) hbase r hr hK
    (hcapture.mono fun _ h => h.2) hdist

theorem finite_ray_exclusion_of_pos_depth_scale_lower_bounds {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ X : Compactness.Foundations.FlowSequence.{u}, ∀ depth scale : ℕ → ℝ,
      ∀ H0 S0 : ℝ, 0 < H0 → 0 < S0 →
      (∀ i, H0 ≤ depth i) → (∀ i, S0 ≤ scale i) →
      (∀ i, (X.interval i).carrier = Icc (-(2 * depth i)) 0) →
      (∀ i, (X.interval i).regular = Ioo (-(2 * depth i)) 0) →
      (∀ i, ConnectedSpace (X.term i).M) →
      ∀ orientation : ∀ i, TangentOrientationSection (X.term i).M,
      (∀ i t, t ∈ (X.interval i).carrier → MetricComplete ((X.term i).atTime t)) →
      (∀ i, ∃ C : ℝ, PointedFlowRmNormSqBounded (X.term i) C) →
      (∀ i, ParabolicallyKappaNoncollapsedBelowScale (X.term i).S (X.interval i)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa) (Real.sqrt (scale i) * sigma)) →
      (∀ i, PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
        (DifferentialGeometry.Analysis.rescalePinchingFunction (scale i) Phi)) →
      (∀ i t, t ∈ Icc (-depth i) 0 → ∀ x,
        2 ≤ (X.term i).S.scalar t x → OrientedWitness (X.term i).S (X.interval i) (orientation i) eps kappa x t) →
      ∀ f : ℕ → ℕ,
      ∀ L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∀ maps : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) L f,
      ∀ conv : Convergence.MetricConvergenceData maps,
      (∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) →
      ∀ hL : PathConnectedSpace L.M,
      let _ : PathConnectedSpace L.M := hL
      let _ : EMetricSpace L.M := L.emetricSpace
      let _ : MetricSpace L.M := EMetricSpace.toMetricSpace
        (fun x y => riemannianEDistOf_ne_top L.metric x y)
      ∀ b alpha : ℝ, 0 < b → 0 < alpha → alpha < 1 / 2000000 →
      (∀ (x : L.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
        0 ≤ metricRm04StandardAt L.metric x v w w v) →
      ∀ g : C(Ico 0 b, L.M), Isometry g →
      Tendsto (fun t => metricScalarAt L.metric (g t))
        (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) atTop →
      ∀ q : UniformSpace.Completion L.M,
      Tendsto (fun t => (g t : UniformSpace.Completion L.M))
        (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) (𝓝 q) →
      (∀ᶠ t : Ico 0 b in comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b),
        Nonempty (Geometry.Neck.SpatialNeck L.metric alpha (g t))) → False := by
  obtain ⟨epsStar, hepsStar, hexclude⟩ :=
    end_cone_exclusion_of_pos_depth_scale_lower_bounds.{u} hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X depth scale H0 S0 hH0 hS0 hdepth hscale
    hcarrier hregular hconnected orientation hcomplete hsource hnoncollapse hpinching hgood
    f L maps conv hcanonical hL
  let _ : PathConnectedSpace L.M := hL
  dsimp only
  let _ : EMetricSpace L.M := L.emetricSpace
  let _ : MetricSpace L.M := EMetricSpace.toMetricSpace
    (fun x y => riemannianEDistOf_ne_top L.metric x y)
  intro b alpha hb ha hsmall hsec g hg hblow q hq hnecks
  obtain ⟨W, hW, hrest⟩ := Geometry.Neck.exists_punctured_cone_end_of_spatial_necks L.metric
    (fun _ _ => rfl) hb ha hsmall hsec g hg hblow q hq hnecks
  let _ : PathConnectedSpace W := hW
  let mW : MetricSpace W :=
    let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
    MetricSpace.ofT0PseudoMetricSpace W
  let _ : MetricSpace W := mW
  let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
  let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
  let eW : PseudoEMetricSpace W :=
    @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
  let _ : WeakPseudoEMetricSpace W :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
  obtain ⟨qW, delta, hdelta, _, _, hcompact, hcover, x, times, _, _, hx, _,
    hQ, hlower, hupper, hcone⟩ := hrest
  have hQ' : Tendsto (fun n => metricScalarAt L.metric (x n : L.M)) atTop atTop := by
    simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hQ
  have hlower' : ∀ᶠ n in atTop,
      ((2 * alpha)⁻¹) ^ 2 / 8 ≤ metricScalarAt L.metric (x n : L.M) *
        dist (x n : UniformSpace.Completion W) qW ^ 2 := by
    exact Eventually.of_forall fun n => by
      simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hlower n
  have hupper' : ∃ B : ℝ, ∀ᶠ n in atTop,
      metricScalarAt L.metric (x n : L.M) *
        dist (x n : UniformSpace.Completion W) qW ^ 2 ≤ B := by
    obtain ⟨B, _, hB⟩ := hupper
    exact ⟨B, by simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hB⟩
  exact hexclude eps heps hle sigma hsigma Phi hPhi X depth scale H0 S0 hH0 hS0
    hdepth hscale hcarrier hregular hconnected orientation hcomplete hsource
    hnoncollapse hpinching hgood f L maps conv hcanonical W hW qW delta hdelta
    hcompact hcover x hx hQ' (((2 * alpha)⁻¹) ^ 2 / 8) (by positivity)
    hlower' hupper' hcone

theorem finite_ray_exclusion_of_minimizing_segment_convergence {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ X : Compactness.Foundations.FlowSequence.{u}, ∀ depth scale : ℕ → ℝ,
      ∀ H0 S0 : ℝ, 0 < H0 → 0 < S0 →
      (∀ i, H0 ≤ depth i) → (∀ i, S0 ≤ scale i) →
      (∀ i, (X.interval i).carrier = Icc (-(2 * depth i)) 0) →
      (∀ i, (X.interval i).regular = Ioo (-(2 * depth i)) 0) →
      (∀ i, ConnectedSpace (X.term i).M) →
      ∀ orientation : ∀ i, TangentOrientationSection (X.term i).M,
      (∀ i t, t ∈ (X.interval i).carrier → MetricComplete ((X.term i).atTime t)) →
      (∀ i, ∃ C : ℝ, PointedFlowRmNormSqBounded (X.term i) C) →
      (∀ i, ParabolicallyKappaNoncollapsedBelowScale (X.term i).S (X.interval i)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.modelNoncollapseFactor * kappa) (Real.sqrt (scale i) * sigma)) →
      (∀ i, PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
        (DifferentialGeometry.Analysis.rescalePinchingFunction (scale i) Phi)) →
      (∀ i t, t ∈ Icc (-depth i) 0 → ∀ x,
        2 ≤ (X.term i).S.scalar t x → OrientedWitness (X.term i).S (X.interval i) (orientation i) eps kappa x t) →
      ∀ f : ℕ → ℕ,
      ∀ L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∀ maps : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) L f,
      ∀ conv : Convergence.MetricConvergenceData maps,
      (∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) →
      ∀ hL : PathConnectedSpace L.M,
      let _ : PathConnectedSpace L.M := hL
      let _ : EMetricSpace L.M := L.emetricSpace
      let _ : MetricSpace L.M := EMetricSpace.toMetricSpace
        (fun x y => riemannianEDistOf_ne_top L.metric x y)
      ∀ b : ℝ, 0 < b →
      ∀ ell : ℕ → ℝ, Tendsto ell atTop (𝓝 b) →
      (∀ R : ℝ, 0 ≤ R → R < b →
        IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) →
      ∀ gamma : ∀ n, ℝ → (X.term (f n)).M,
      (∀ n, gamma n 0 = (X.term (f n)).basepoint) →
      (∀ n, ∀ s ∈ Icc 0 (ell n), ∀ t ∈ Icc 0 (ell n),
        riemannianEDistOf ((X.term (f n)).S.metric 0) (gamma n s) (gamma n t) =
          ENNReal.ofReal |s - t|) →
      (∀ (x : L.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
        0 ≤ metricRm04StandardAt L.metric x v w w v) →
      ∀ g : C(Ico 0 b, L.M), Isometry g →
      (∀ t : Ico 0 b,
        Tendsto (fun n => (maps.partialDiffeomorph n).symm (gamma n t)) atTop (𝓝 (g t))) →
      Tendsto (fun n => (X.term (f n)).S.scalar 0 (gamma n (ell n))) atTop atTop →
      Tendsto (fun t => metricScalarAt L.metric (g t))
        (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) atTop →
      ∀ q : UniformSpace.Completion L.M,
      Tendsto (fun t => (g t : UniformSpace.Completion L.M))
        (comap (Subtype.val : Ico 0 b → ℝ) (𝓝 b)) (𝓝 q) →
      False := by
  obtain ⟨epsEnd, hepsEnd, hexclude⟩ :=
    finite_ray_exclusion_of_pos_depth_scale_lower_bounds.{u} hkappa
  obtain ⟨epsNeck, hepsNeck, hneck⟩ :=
    exists_spatial_necks_on_limit_segment_of_windowed_models.{u} kappa
      (alpha := 1 / 4000000) (by norm_num) (by norm_num)
  refine ⟨min epsEnd epsNeck, lt_min hepsEnd hepsNeck, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X depth scale H0 S0 hH0 hS0 hdepth hscale
    hcarrier hregular hconnected orientation hcomplete hsource hnoncollapse hpinching hgood
    f L maps conv hcanonical hL
  let _ : PathConnectedSpace L.M := hL
  dsimp only
  let _ : EMetricSpace L.M := L.emetricSpace
  let _ : MetricSpace L.M := EMetricSpace.toMetricSpace
    (fun x y => riemannianEDistOf_ne_top L.metric x y)
  intro b hb ell hell hcompact gamma hstart hmin hsec g hg hconv hy hblow q hq
  have hmodels (tau : Ico 0 b) : ∀ᶠ n in atTop,
      2 ≤ (X.term (f n)).S.scalar 0 (gamma n tau) →
        ∃ W : WindowedModelWitness eps kappa (X.term (f n)).S (X.interval (f n)) (gamma n tau) 0,
          (∀ s ∈ Ioo (-modelDepth eps) 0,
            parabolicTime 0 ((X.term (f n)).S.scalar 0 (gamma n tau)) s ∈
              (X.interval (f n)).regular) ∧
          Nonempty (TangentOrientationSection W.model.M) := by
    apply Eventually.of_forall
    intro n hQ
    have hdepthpos : 0 < depth (f n) := hH0.trans_le (hdepth (f n))
    obtain ⟨W, o, _⟩ := hgood (f n) 0 ⟨by linarith only [hdepthpos], le_rfl⟩
      (gamma n tau) hQ
    refine ⟨W, ?_, ⟨o⟩⟩
    intro s hs
    have hQpos := W.scalar_pos
    have hstartWindow := W.window_mem (left_mem_Icc.mpr
      (sub_le_self 0 (inv_nonneg.mpr (mul_nonneg W.eps_pos.le hQpos.le))))
    rw [hcarrier (f n)] at hstartWindow
    rw [hregular (f n)]
    have hdivide : -(eps * (X.term (f n)).S.scalar 0 (gamma n tau))⁻¹ <
        s / ((X.term (f n)).S.scalar 0 (gamma n tau)) := by
      have hh := (div_lt_div_iff_of_pos_right hQpos).mpr hs.1
      simpa only [modelDepth, neg_div, div_eq_mul_inv, mul_inv_rev, mul_comm, neg_mul] using hh
    exact ⟨by dsimp only [parabolicTime]; linarith [hstartWindow.1],
      by dsimp only [parabolicTime]; linarith [div_neg_of_neg_of_pos hs.2 hQpos]⟩
  have hnecks := hneck X f L maps conv hcanonical b hb ell hell hcompact gamma
    hstart hmin g hconv hy hblow eps (hle.trans (min_le_right _ _)) hmodels
  exact hexclude eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi X depth scale
    H0 S0 hH0 hS0 hdepth hscale hcarrier hregular hconnected orientation hcomplete hsource
    hnoncollapse hpinching hgood f L maps conv hcanonical hL b (1 / 4000000)
    hb (by norm_num) (by norm_num) hsec g hg hblow q hq hnecks

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
