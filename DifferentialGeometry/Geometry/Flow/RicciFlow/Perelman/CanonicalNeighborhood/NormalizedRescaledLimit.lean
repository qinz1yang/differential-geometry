module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompositionComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedLocalBackwardFlow
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ScalarRescaling
public import DifferentialGeometry.Geometry.Comparison.MetricDistanceTransfer
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedCurvatureWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedReindexing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedRescaling
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedRescaling
public import DifferentialGeometry.Topology.MetricSpace.CompactBall

public section

public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Neck

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2

private theorem eventually_source_ball_capture_near_completion_endpoint
    {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (hmetric : ∀ x y : W, edist x y = riemannianEDistOf g x y)
    (X : Compactness.Foundations.FlowSequence.{u})
    (maps : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (X.term i).M ∞)
    (hsource : ∀ K : Set W, IsCompact K → ∀ᶠ i in atTop, K ⊆ (maps i).source)
    (hcomp : ∀ K : Set W, IsCompact K → ∀ᶠ i in atTop,
      ∀ y ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        g.inner y v v ≤ 4 * ((X.term i).S.metric 0).inner (maps i y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps i) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps i) y v) ∧
        ((X.term i).S.metric 0).inner (maps i y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps i) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps i) y v) ≤ 4 * g.inner y v v)
    {q : UniformSpace.Completion W} {r : ℝ} (hr : 0 < r)
    (hcompact : IsCompact (Metric.closedBall q r))
    (hcover : Metric.closedBall q r ⊆ insert q (range (fun x : W => (x : UniformSpace.Completion W))))
    {x : ℕ → W} (hx : Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 q))
    {Q : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hquant : ∀ᶠ n in atTop, (16 * a) ^ 2 < Q n * dist (x n : UniformSpace.Completion W) q ^ 2) :
    ∀ᶠ n in atTop, 0 < Q n ∧
      IsCompact (riemannianClosedBallOf g (x n) (8 * a / Real.sqrt (Q n))) ∧
      (∀ y ∈ riemannianClosedBallOf g (x n) (8 * a / Real.sqrt (Q n)),
        dist (x n : UniformSpace.Completion W) q / 2 < dist (y : UniformSpace.Completion W) q ∧
          dist (y : UniformSpace.Completion W) q < 3 * dist (x n : UniformSpace.Completion W) q / 2) ∧
      ∀ᶠ i in atTop,
        riemannianClosedBallOf ((X.term i).S.metric 0) (maps i (x n)) (2 * a / Real.sqrt (Q n)) ⊆
          (maps i) '' riemannianClosedBallOf g (x n) (8 * a / Real.sqrt (Q n)) ∧
        (maps i) '' riemannianClosedBallOf g (x n) (a / Real.sqrt (Q n)) ⊆
          riemannianClosedBallOf ((X.term i).S.metric 0) (maps i (x n)) (2 * a / Real.sqrt (Q n)) := by
  have heq (p : W) (R : ℝ) (hR : 0 ≤ R) : riemannianClosedBallOf g p R = Metric.closedBall p R := by
    ext y
    change riemannianEDistOf g p y ≤ ENNReal.ofReal R ↔ dist y p ≤ R
    rw [← hmetric, edist_dist, ENNReal.ofReal_le_ofReal_iff hR, dist_comm]
  have hballs := UniformSpace.Completion.coe_isometry.eventually_isCompact_scaled_closedBall
    hr hcompact hcover hx (show 0 < 8 * a by positivity)
    (by simpa only [show 2 * (8 * a) = 16 * a by ring] using hquant)
  filter_upwards [hballs] with n hn
  obtain ⟨hQ, hK, hrad⟩ := hn
  have hs : 0 < Real.sqrt (Q n) := Real.sqrt_pos.mpr hQ
  have hR : 0 < 8 * a / Real.sqrt (Q n) := by positivity
  have hsmall : 0 < a / Real.sqrt (Q n) := by positivity
  rw [← heq _ _ hR.le] at hK hrad
  refine ⟨hQ, hK, hrad, ?_⟩
  filter_upwards [hsource _ hK, hcomp _ hK] with i hsrc hcmp
  refine ⟨?_, ?_⟩
  · apply DifferentialGeometry.Geometry.Comparison.PartialDiffeomorph.closedBall_subset_image_closedBall_of_metric_lower g ((X.term i).S.metric 0)
      (maps i) (x n) hR (by norm_num : 0 < (2 : ℝ))
      (show 2 * a / Real.sqrt (Q n) < (8 * a / Real.sqrt (Q n)) / 2 by
        simp only [div_eq_mul_inv] at hsmall ⊢
        nlinarith only [hsmall]) hK hsrc
    intro y hy v
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using (hcmp y hy v).1
  · rintro z ⟨y, hy, rfl⟩
    have hc : x n ∈ riemannianClosedBallOf g (x n) (a / Real.sqrt (Q n)) := by
      change riemannianEDistOf g (x n) (x n) ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le
    have hd := Geometry.Comparison.crossModel_edist_le_of_metric_upper g ((X.term i).S.metric 0) (maps i) (x n)
      (by norm_num : 0 < (2 : ℝ)) hsmall.le
      (show 3 * (a / Real.sqrt (Q n)) < 8 * a / Real.sqrt (Q n) by
        simp only [div_eq_mul_inv] at hsmall ⊢
        nlinarith only [hsmall])
      hsrc (fun y hy v => by
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using (hcmp y hy v).2) hc hy
    change riemannianEDistOf ((X.term i).S.metric 0) (maps i (x n)) (maps i y) ≤ _
    calc
      _ ≤ ENNReal.ofReal 2 * riemannianEDistOf g (x n) y := hd
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (a / Real.sqrt (Q n)) := mul_le_mul' le_rfl hy
      _ = ENNReal.ofReal (2 * a / Real.sqrt (Q n)) := by
        rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        congr 1
        ring

private theorem eventually_source_ball_capture_on_open_end
    (X : Compactness.Foundations.FlowSequence.{u}) (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) {f : ℕ → ℕ}
    (maps : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) L f)
    (hcomp : ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      ∀ y ∈ maps.source i, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (1 - eta) * L.metric.inner y v v ≤
          ((X.term (f i)).S.metric 0).inner (maps.partialDiffeomorph i y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v) ∧
        ((X.term (f i)).S.metric 0).inner (maps.partialDiffeomorph i y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v) ≤
          (1 + eta) * L.metric.inner y v v)
    (W : TopologicalSpace.Opens L.M) [PathConnectedSpace W] :
    let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
    let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
    ∀ {q : UniformSpace.Completion W} {r : ℝ}, 0 < r →
      IsCompact (Metric.closedBall q r) →
      Metric.closedBall q r ⊆ insert q (range (fun x : W => (x : UniformSpace.Completion W))) →
      ∀ {x : ℕ → W}, Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 q) →
      ∀ {Q : ℕ → ℝ} {a : ℝ}, 0 < a →
      (∀ᶠ n in atTop, (16 * a) ^ 2 < Q n * dist (x n : UniformSpace.Completion W) q ^ 2) →
      ∀ᶠ n in atTop, 0 < Q n ∧
        IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n) (8 * a / Real.sqrt (Q n))) ∧
        (∀ y ∈ riemannianClosedBallOf (L.metric.restrictOpen W) (x n) (8 * a / Real.sqrt (Q n)),
          dist (x n : UniformSpace.Completion W) q / 2 < dist (y : UniformSpace.Completion W) q ∧
            dist (y : UniformSpace.Completion W) q < 3 * dist (x n : UniformSpace.Completion W) q / 2) ∧
        ∀ᶠ i in atTop,
          riemannianClosedBallOf (M := (X.term (f i)).M) ((X.term (f i)).S.metric 0)
              (maps.partialDiffeomorph i (x n : L.M)) (2 * a / Real.sqrt (Q n)) ⊆
            (fun y : W => maps.partialDiffeomorph i (y : L.M)) ''
              riemannianClosedBallOf (L.metric.restrictOpen W) (x n) (8 * a / Real.sqrt (Q n)) ∧
          (fun y : W => maps.partialDiffeomorph i (y : L.M)) ''
              riemannianClosedBallOf (L.metric.restrictOpen W) (x n) (a / Real.sqrt (Q n)) ⊆
            riemannianClosedBallOf (M := (X.term (f i)).M) ((X.term (f i)).S.metric 0)
              (maps.partialDiffeomorph i (x n : L.M)) (2 * a / Real.sqrt (Q n)) := by
  dsimp only
  let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
  let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
  intro q r hr hcompact hcover x hx Q a ha hquant
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) W ⟨x 0⟩
  let F : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (X.term (f i)).M ∞ :=
    fun i => inc.trans (maps.partialDiffeomorph i)
  have hsrc (K : Set W) (hK : IsCompact K) : ∀ᶠ i in atTop, K ⊆ (F i).source := by
    obtain ⟨N, hN⟩ := maps.source_subset (hK.image continuous_subtype_val)
    filter_upwards [eventually_ge_atTop N] with i hi
    intro y hy
    change y ∈ (inc.trans (maps.partialDiffeomorph i)).source
    rw [PartialDiffeomorph.trans_source]
    exact ⟨mem_univ _, hN i hi ⟨y, hy, rfl⟩⟩
  have hcmp (K : Set W) (hK : IsCompact K) : ∀ᶠ i in atTop,
      ∀ y ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (L.metric.restrictOpen W).inner y v v ≤
          4 * ((X.term (f i)).S.metric 0).inner (F i y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) y v) ∧
        ((X.term (f i)).S.metric 0).inner (F i y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) y v) ≤
          4 * (L.metric.restrictOpen W).inner y v v := by
    obtain ⟨N, hN⟩ := hcomp (1 / 2) (by norm_num)
    filter_upwards [hsrc K hK, eventually_ge_atTop N] with i hi hiN
    intro y hy v
    have hmem : (y : L.M) ∈ maps.source i := (hi hy).2
    have hderiv : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) y v =
        mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) (y : L.M) v := by
      have hd := mfderiv_comp y
        ((maps.partialDiffeomorph i).mdifferentiableAt (by simp) hmem)
        (hasMFDerivAt_subtype_val (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) W y).mdifferentiableAt
      rw [mfderiv_subtype_val] at hd
      exact DFunLike.congr_fun hd v
    have hh := hN i hiN y hmem v
    have hval : F i y = maps.partialDiffeomorph i (y : L.M) := rfl
    rw [SmoothRiemannianMetric.restrictOpen_inner, hderiv, hval]
    constructor <;> linarith only [hh.1, hh.2]
  exact eventually_source_ball_capture_near_completion_endpoint (L.metric.restrictOpen W)
    (fun _ _ => rfl) ⟨X.interval ∘ f, fun i => X.term (f i)⟩ F hsrc hcmp
    hr hcompact hcover hx ha hquant

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.normalized_end_scaled_square_bound {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1 / 2) : (16 * a) ^ 2 ≤ 64 := by
  nlinarith only [ha, ha1]

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.normalized_end_scalar_interval {Q : ℝ} (hQ : 0 < Q) :
    Q / 2 < Q ∧ Q < 2 * Q := by
  constructor <;> linarith only [hQ]

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.normalized_end_curvature_radius_bound {a c Q : ℝ}
    (ha : 0 < a) (hac : a ≤ c / 4) (hQ : 0 < Q) :
    2 * a / Real.sqrt Q ≤ c / Real.sqrt (2 * Q) := by
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  apply (div_le_div_iff₀ hs (Real.sqrt_pos.mpr (by positivity))).mpr
  have hsqrt : Real.sqrt (2 * Q) ≤ 2 * Real.sqrt Q := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith only [Real.sq_sqrt hQ.le, hQ]⟩
  nlinarith only [mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * a),
    mul_le_mul_of_nonneg_right hac hs.le]

theorem exists_parabolic_curvature_bound_on_normalized_end {kappa : ℝ} :
    ∃ epsStar a tau C : ℝ, 0 < epsStar ∧ 0 < a ∧ a ≤ 1 / 2 ∧ 0 < tau ∧ 0 < C ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar → ∀ sigma : ℝ, 0 < sigma →
        ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ f : ℕ → ℕ, StrictMono f →
          ∀ L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
          ∀ maps : Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f,
          ∀ conv : Convergence.MetricConvergenceData maps,
          (∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) →
          (∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
            ∀ y ∈ maps.source i, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
              (1 - eta) * L.metric.inner y v v ≤
                ((X.term (f i)).S.metric 0).inner (maps.partialDiffeomorph i y)
                  (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v)
                  (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v) ∧
              ((X.term (f i)).S.metric 0).inner (maps.partialDiffeomorph i y)
                  (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v)
                  (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v) ≤
                (1 + eta) * L.metric.inner y v v) →
          ∀ W : TopologicalSpace.Opens L.M, ∀ hW : PathConnectedSpace W,
          let _ : PathConnectedSpace W := hW
          let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
          let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
          ∀ {q : UniformSpace.Completion W} {r : ℝ}, 0 < r →
            IsCompact (Metric.closedBall q r) →
            Metric.closedBall q r ⊆ insert q (range (fun x : W => (x : UniformSpace.Completion W))) →
            ∀ x : ℕ → W, Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 q) →
            let Q : ℕ → ℝ := fun n => metricScalarAt L.metric (x n : L.M)
            Tendsto Q atTop atTop →
            (∀ᶠ n in atTop, 196 < Q n * dist (x n : UniformSpace.Completion W) q ^ 2) →
            ∀ᶠ n in atTop, 1 ≤ Q n ∧
              IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n) (8 * a / Real.sqrt (Q n))) ∧
              (∀ y ∈ riemannianClosedBallOf (L.metric.restrictOpen W) (x n) (8 * a / Real.sqrt (Q n)),
                dist (x n : UniformSpace.Completion W) q / 2 < dist (y : UniformSpace.Completion W) q ∧
                  dist (y : UniformSpace.Completion W) q < 3 * dist (x n : UniformSpace.Completion W) q / 2) ∧
              ∀ᶠ i in atTop,
                (X.term (f i)).S.scalar 0 (maps.partialDiffeomorph i (x n : L.M)) ∈
                  Ioo (Q n / 2) (2 * Q n) ∧
                riemannianClosedBallOf (M := (X.term (f i)).M) ((X.term (f i)).S.metric 0)
                    (maps.partialDiffeomorph i (x n : L.M)) (2 * a / Real.sqrt (Q n)) ⊆
                  (fun y : W => maps.partialDiffeomorph i (y : L.M)) ''
                    riemannianClosedBallOf (L.metric.restrictOpen W) (x n) (8 * a / Real.sqrt (Q n)) ∧
                (fun y : W => maps.partialDiffeomorph i (y : L.M)) ''
                    riemannianClosedBallOf (L.metric.restrictOpen W) (x n) (a / Real.sqrt (Q n)) ⊆
                  riemannianClosedBallOf (M := (X.term (f i)).M) ((X.term (f i)).S.metric 0)
                    (maps.partialDiffeomorph i (x n : L.M)) (2 * a / Real.sqrt (Q n)) ∧
                Icc (-tau / Q n) 0 ⊆ (X.interval (f i)).carrier ∧
                ∀ t ∈ Icc (-tau / Q n) 0,
                  ∀ y ∈ riemannianClosedBallOf ((X.term (f i)).S.metric 0)
                    (maps.partialDiffeomorph i (x n : L.M)) (2 * a / Real.sqrt (Q n)),
                    Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (X.term (f i)).S t y) ≤ C * Q n := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ :=
    exists_parabolic_curvature_bound_at_terminal_scalar_scale.{u}
  let a : ℝ := min (1 / 2) (c / 4)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 / 2 := min_le_left _ _
  have hac : a ≤ c / 4 := min_le_right _ _
  refine ⟨epsStar, a, c / 2, 2 * C, hepsStar, ha, ha1, by positivity, by positivity, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X f hf L maps conv hcanonical hcomp W hW
  let _ : PathConnectedSpace W := hW
  dsimp only
  let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
  let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
  intro q r hr hcompact hcover x hx
  let Q : ℕ → ℝ := fun n => metricScalarAt L.metric (x n : L.M)
  change Tendsto Q atTop atTop → _
  intro hQ hquant
  have hquant' : ∀ᶠ n in atTop,
      (16 * a) ^ 2 < Q n * dist (x n : UniformSpace.Completion W) q ^ 2 := by
    filter_upwards [hquant] with n hn
    exact (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.normalized_end_scaled_square_bound ha ha1).trans_lt
      (lt_trans (by norm_num : (64 : ℝ) < 196) hn)
  have hcapture := eventually_source_ball_capture_on_open_end
    X.toFlowSequence L maps hcomp W hr hcompact hcover hx ha hquant'
  have hwindow := hf.tendsto_atTop (hprop eps heps hle sigma hsigma Phi hPhi X)
  filter_upwards [hcapture, hQ.eventually_ge_atTop 1] with n hn hQn
  obtain ⟨hQpos, hK, hradial, hcap⟩ := hn
  refine ⟨hQn, hK, hradial, ?_⟩
  have hscalar := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains
    conv hcanonical (x n : L.M)
  have hscalar_bounds := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.normalized_end_scalar_interval hQpos
  have hscalar' : ∀ᶠ i in atTop,
      (X.term (f i)).S.scalar 0 (maps.partialDiffeomorph i (x n : L.M)) ∈ Ioo (Q n / 2) (2 * Q n) :=
    hscalar.eventually (Ioo_mem_nhds hscalar_bounds.1 hscalar_bounds.2)
  filter_upwards [hcap, hwindow, hscalar'] with i hcap_i hwin_i hscalar_i
  obtain ⟨hcarrier, hcurv⟩ := hwin_i (2 * Q n) (hQn.trans hscalar_bounds.2.le)
    (maps.partialDiffeomorph i (x n : L.M)) hscalar_i.2.le
  have htime : -(c / 2) / Q n = -c / (2 * Q n) := by ring
  have hrad := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.normalized_end_curvature_radius_bound ha hac hQpos
  refine ⟨hscalar_i, hcap_i.1, hcap_i.2, ?_, ?_⟩
  · simpa only [← htime, Q] using hcarrier
  · intro t ht y hy
    have hb := hcurv t (by
      change t ∈ Icc (-(c / 2) / Q n) 0 at ht
      simpa only [htime] using ht) y
      (hy.trans (ENNReal.ofReal_le_ofReal hrad))
    exact hb.trans_eq (show C * (2 * Q n) = (2 * C) * Q n by ring)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

public section

open DifferentialGeometry.Topology.Homotopy.LoopModel

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem exists_terminal_rescaled_source_comparison
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (maps : Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f)
    (conv : Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (W : TopologicalSpace.Opens L.M) (x : ℕ → W)
    {R : ℝ} (hR : 0 < R)
    (hQ : ∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
      (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M))))) :
    ∃ k : ℕ → ℕ, ∃ hk : StrictMono k,
      ∃ hq : ∀ n, 1 ≤ (X.term (f (k n))).S.scalar 0
        (maps.partialDiffeomorph (k n) (x n : L.M)),
      let q : ℕ → ℝ := fun n => (X.term (f (k n))).S.scalar 0
        (maps.partialDiffeomorph (k n) (x n : L.M))
      let G := fun n => scaleMetric (q n) (lt_of_lt_of_le zero_lt_one (hq n))
        (L.metric.restrictOpen W)
      let Y := (X.reindex (f ∘ k) (hf.comp hk)).terminalCurvatureRescale
        (fun n => maps.partialDiffeomorph (k n) (x n : L.M)) hq
      let H := fun n => (Y.term n).S.metric 0
      let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) W ⟨x 0⟩
      let F := fun n => inc.trans (maps.partialDiffeomorph (k n))
      Tendsto (fun n => q n / metricScalarAt L.metric (x n : L.M)) atTop (𝓝 1) ∧
      ∀ n, IsCompact (riemannianClosedBallOf (G n) (x n) R) ∧
        riemannianClosedBallOf (G n) (x n) R ⊆ (F n).source ∧
        (∀ y ∈ riemannianClosedBallOf (G n) (x n) R, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
          (1 - 1 / ((n : ℝ) + 2)) * (G n).inner y v v ≤
            (H n).inner (F n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F n) y v) ∧
          (H n).inner (F n y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F n) y v) ≤
            (1 + 1 / ((n : ℝ) + 2)) * (G n).inner y v v) ∧
        riemannianClosedBallOf (H n) (F n (x n)) (R / 4) ⊆
          (F n) '' riemannianClosedBallOf (G n) (x n) R ∧
        (∀ y ∈ riemannianClosedBallOf (G n) (x n) (R / 8),
          ∀ z ∈ riemannianClosedBallOf (G n) (x n) (R / 8),
            Real.sqrt (1 - 1 / ((n : ℝ) + 2)) * DifferentialGeometry.Geometry.Neck.metricDistance (G n) y z ≤
              DifferentialGeometry.Geometry.Neck.metricDistance (H n) (F n y) (F n z) ∧
            DifferentialGeometry.Geometry.Neck.metricDistance (H n) (F n y) (F n z) ≤
              Real.sqrt (1 + 1 / ((n : ℝ) + 2)) * DifferentialGeometry.Geometry.Neck.metricDistance (G n) y z) := by
  obtain ⟨k, hk, hq, hcomp⟩ := Convergence.exists_scalar_rescaled_source_comparison
    (X.toFlowSequence.atTime 0) f L maps conv hcanonical W x hR hQ hcompact
  refine ⟨k, hk, hq, ?_⟩
  dsimp only
  simpa only [NormalizedSequence.terminalCurvatureRescale, Compactness.Foundations.FlowSequence.terminalCurvatureRescale,
    NormalizedSequence.reindex, parabolicSolution_metric, parabolicTime_zero, Function.comp_apply,
    DifferentialGeometry.Geometry.Neck.metricDistance, Compactness.Foundations.FlowSequence.atTime, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.atTime, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, metricScalarAt, parabolicSolution, parabolicTime,
    zero_add, zero_div, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using! hcomp

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
universe u v
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private theorem exists_connected_terminal_patch
    (P : PointedRiemannianManifold.{0, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M))
    (hS : IsSolutionOn S D) (hterminal : S.metric 0 = P.metric)
    {tau : ℝ} (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.metric t) 0 univ)
    (hscalar : metricScalarAt P.metric P.basepoint = 1) :
    let _ : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace ThreeSpace P.M
    ∃ U : TopologicalSpace.Opens P.M, ∃ hp : P.basepoint ∈ U,
      ∃ hpath : PathConnectedSpace U,
      let _ : PathConnectedSpace U := hpath
      let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
      let _ : PseudoMetricSpace U := (P.metric.restrictOpen U).toPseudoMetricSpace
      let _ : MetricSpace U := MetricSpace.ofT0PseudoMetricSpace U
      IsSolutionOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen S U) D ∧
        (∀ t ∈ Icc (-tau) 0, SecLower ((S.metric t).restrictOpen U) 0 univ) ∧
        metricScalarAt ((S.metric 0).restrictOpen U) ⟨P.basepoint, hp⟩ = 1 ∧
        ∀ x y : U, edist x y = riemannianEDistOf ((S.metric 0).restrictOpen U) x y := by
  let _ : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace ThreeSpace P.M
  dsimp only
  let U : TopologicalSpace.Opens P.M := ⟨riemannianBallOf P.metric P.basepoint 1,
    isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist
      P.metric P.basepoint) continuous_const⟩
  have hp : P.basepoint ∈ U := by
    change riemannianEDistOf P.metric P.basepoint P.basepoint < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    norm_num
  have hpath : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_riemannianBallOf P.metric P.basepoint zero_lt_one)
  refine ⟨U, hp, hpath, ?_⟩
  let _ : PathConnectedSpace U := hpath
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  let _ : PseudoMetricSpace U := (P.metric.restrictOpen U).toPseudoMetricSpace
  let _ : MetricSpace U := MetricSpace.ofT0PseudoMetricSpace U
  refine ⟨DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen S hS U, ?_, ?_, ?_⟩
  · intro t ht x _ v w
    have hslots : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
      funext i
      fin_cases i <;> rfl
    have hcurv : 0 ≤ metricRm04StandardAt (S.metric t) (x : P.M) v w w v := by
      erw [metricRm04StandardAt_apply]
      have hh := hsec t ht x (mem_univ _) v w
      simp only [zero_mul] at hh
      convert hh using 1
      congr 1
      funext i
      fin_cases i <;> rfl
    have hr := metricRm04StandardAt_restrictOpen (S.metric t) U x v w w v
    simp only [mfderiv_subtype_val_apply] at hr
    simpa only [zero_mul, ← metricRm04StandardAt_apply, hslots, hr] using hcurv
  · rw [RicciRestriction.metricScalarAt_restrictOpen, hterminal]
    exact hscalar
  · intro x y
    rw [hterminal]
    rfl

theorem exists_local_backward_limit_with_end_comparison
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      ∀ (N : Type v) [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N],
      ∀ H : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N, ∀ x : ℕ → N,
      ∀ B : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N (X.term i).M ∞,
      ∀ R : ℝ, 0 < R →
      (∀ i, riemannianClosedBallOf (H i) (x i) R ⊆ (B i).source) →
      (∀ i, B i (x i) = (X.term i).basepoint) →
      (∀ i, riemannianClosedBallOf ((X.term i).S.metric 0)
        (X.term i).basepoint (R / 4) ⊆ (B i) '' riemannianClosedBallOf (H i) (x i) R) →
      (∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        ∀ y ∈ riemannianClosedBallOf (H i) (x i) R, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
          (1 - eta) * (H i).inner y v v ≤ ((X.term i).S.metric 0).inner (B i y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B i) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B i) y v) ∧
          ((X.term i).S.metric 0).inner (B i y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B i) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B i) y v) ≤
              (1 + eta) * (H i).inner y v v) →
      ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ P : PointedRiemannianManifold.{0, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∃ hpath : PathConnectedSpace P.M,
      ∃ tau : ℝ, ∃ htau : 0 < tau,
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M),
      ∃ C : ℕ → PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M N ∞,
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-tau) 0 (by linarith)) ∧ S.metric 0 = P.metric ∧
        (∀ t ∈ Icc (-tau) 0, SecLower (S.metric t) 0 univ) ∧
        metricScalarAt P.metric P.basepoint = 1 ∧
        (∀ i, C i P.basepoint = x (f i)) ∧
        ∃ r : ℝ, 0 < r ∧ IsCompact (riemannianClosedBallOf P.metric P.basepoint r) ∧
          (∀ᶠ i in atTop, riemannianClosedBallOf P.metric P.basepoint r ⊆ (C i).source ∧
            riemannianClosedBallOf (H (f i)) (x (f i)) (r / 4) ⊆
              (C i) '' riemannianClosedBallOf P.metric P.basepoint r) ∧
          ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
            ∀ a ∈ riemannianClosedBallOf P.metric P.basepoint r,
              ∀ b ∈ riemannianClosedBallOf P.metric P.basepoint r,
                |DifferentialGeometry.Geometry.Neck.metricDistance (H (f i)) (C i a) (C i b) - DifferentialGeometry.Geometry.Neck.metricDistance P.metric a b| < eta := by
  obtain ⟨epsStar, tau, r0, hepsStar, htau, _, hlimit⟩ :=
    exists_nonnegative_local_backward_limit.{u} hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X N top chart smooth t2 H x B R hR hB hBbase hcapture hBconv
  obtain ⟨f, hf, L, V, hp, F, ht0, S, _, hsource, hbase, _, _, _, hpull,
    hconv, _, rho, _, g, hg0, hgsol, hgsec, hgscalar, _⟩ :=
    hlimit eps heps hle sigma hsigma Phi hPhi X
  let P0 : PointedRiemannianManifold.{0, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel := {
    M := V
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    t2 := inferInstance
    sigmaCompact := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel V.isOpen)
    t2TangentBundle := inferInstance
    metric := L.metric.restrictOpen V
    basepoint := ⟨L.basepoint, hp⟩ }
  let T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P0.M) := {metric := g}
  have hT : T.metric 0 = P0.metric := hg0
  have hscalar0 := hg0 ▸ hgscalar
  have hgsolT : IsSolutionOn T (Analysis.TimeInterval.RealTimeInterval.closed (-(tau / 2)) 0 (by linarith)) := by
    apply isSolutionOn_cast hgsol
    · change Icc (-tau / 2) 0 = Icc (-(tau / 2)) 0
      simp only [neg_div]
    · change Ioo (-tau / 2) 0 = Ioo (-(tau / 2)) 0
      simp only [neg_div]
  obtain ⟨U, hpU, hpath, hsolU, hsecU, hscalarU, hmetricU⟩ :=
    exists_connected_terminal_patch P0 T hgsolT hT
      (tau := tau / 2) (by simpa only [T, P0, neg_div] using hgsec) hscalar0
  let _ : PathConnectedSpace U := hpath
  let _ : LocallyCompactSpace P0.M := ChartedSpace.locallyCompactSpace ThreeSpace P0.M
  let _ : SigmaCompactSpace P0.M := P0.sigmaCompact
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  let _ : PseudoMetricSpace U := (P0.metric.restrictOpen U).toPseudoMetricSpace
  let _ : MetricSpace U := MetricSpace.ofT0PseudoMetricSpace U
  let P : PointedRiemannianManifold.{0, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel := {
    M := U
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    t2 := inferInstance
    sigmaCompact := inferInstance
    t2TangentBundle := inferInstance
    metric := P0.metric.restrictOpen U
    basepoint := ⟨P0.basepoint, hpU⟩ }
  have hTU : (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen T U).metric 0 = P.metric := by
    change (T.metric 0).restrictOpen U = P0.metric.restrictOpen U
    rw [hT]
  have hmetricP : ∀ a b : P.M, edist a b = riemannianEDistOf P.metric a b := by
    intro a b
    rw [← hTU]
    exact hmetricU a b
  let incV := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) V ⟨L.basepoint, hp⟩
  let incU := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨P0.basepoint, hpU⟩
  let A := fun i => incU.trans (incV.trans (F i))
  have hA (i : ℕ) (y : P.M) : y ∈ (A i).source :=
    ⟨mem_univ _, mem_univ _, hsource i (subset_closure y.val.property)⟩
  have hAbase (i : ℕ) : A i P.basepoint = (X.term (f i)).basepoint := hbase i
  have hAd (i : ℕ) (y : P.M) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (A i) y v = mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) (y.val : L.M) v := by
    have hF := (F i).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      (hsource i (subset_closure y.val.property))
    have hV := (contMDiff_subtype_val (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (U := V) (n := ∞)).mdifferentiableAt (by simp) (x := y.val)
    have hU := (contMDiff_subtype_val (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (U := U) (n := ∞)).mdifferentiableAt (by simp) (x := y)
    change mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (((F i : L.M → (X.term (f i)).M) ∘ Subtype.val) ∘ Subtype.val) y v = _
    erw [mfderiv_comp y (hF.comp _ hV) hU, ContinuousLinearMap.comp_apply,
      mfderiv_subtype_val_apply, mfderiv_comp y.val hF hV, ContinuousLinearMap.comp_apply,
      mfderiv_subtype_val_apply]
  let G := fun i => ((S i).metric 0).restrictOpen U
  have hG (i : ℕ) (y : P.M) (_hy : y ∈ (A i).source) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :=
    (hAd i y v).symm ▸ ((hAd i y w).symm ▸ hpull i 0 y.val v w)
  have hGconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G P.metric P.metric := hconv.restrictOpen U
  let C := fun i => (A i).trans (B (f i)).symm
  obtain ⟨r, hr, hKr, hCbase, hcover, hdist⟩ :=
    Convergence.exists_inverse_composition_distance_comparison P.metric hmetricP P.basepoint
      ((X.reindex f hf).toFlowSequence.atTime 0) A
      (fun _ _ => Eventually.of_forall fun i _ _ => hA i _)
      hAbase G hG (fun K hK => hGconv K hK 0)
      (fun i => H (f i)) (fun i => x (f i)) (fun i => B (f i))
      hR (fun i => hB (f i)) (fun i => hBbase (f i)) (fun i => hcapture (f i))
      (fun eta heta => hf.tendsto_atTop (hBconv eta heta))
  refine ⟨f, hf, P, hpath, tau / 2, by positivity, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen T U, C,
    hsolU, hTU, hsecU, ?_, hCbase, r, hr, hKr, hcover, ?_⟩
  · rw [← hTU]
    exact hscalarU
  · exact hdist

theorem exists_terminal_rescaled_local_backward_limit {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      ∀ f : ℕ → ℕ, StrictMono f →
      ∀ L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∀ maps : Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f,
      ∀ conv : Convergence.MetricConvergenceData maps,
      (∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) →
      ∀ W : TopologicalSpace.Opens L.M, ∀ x : ℕ → W,
      ∀ R : ℝ, 0 < R →
      (∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M)) →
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
  intro eps heps hle sigma hsigma Phi hPhi X f hf L maps conv hcanonical W x R hR hQ hcompact
  obtain ⟨k, hk, hq, hratio, hcmp⟩ := exists_terminal_rescaled_source_comparison X f hf L
    maps conv hcanonical W x hR hQ hcompact
  let q := fun n => (X.term (f (k n))).S.scalar 0 (maps.partialDiffeomorph (k n) (x n : L.M))
  let H := fun n => scaleMetric (q n) (lt_of_lt_of_le zero_lt_one (hq n)) (L.metric.restrictOpen W)
  let Y := (X.reindex (f ∘ k) (hf.comp hk)).terminalCurvatureRescale
    (fun n => maps.partialDiffeomorph (k n) (x n : L.M)) hq
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) W ⟨x 0⟩
  let B := fun n => inc.trans (maps.partialDiffeomorph (k n))
  have hBbase (n : ℕ) : B n (x n) = (Y.term n).basepoint := rfl
  have hBconv : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (H n) (x n) R, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (1 - eta) * (H n).inner y v v ≤ ((Y.term n).S.metric 0).inner (B n y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B n) y v) ∧
        ((Y.term n).S.metric 0).inner (B n y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B n) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (B n) y v) ≤
            (1 + eta) * (H n).inner y v v := by
    intro eta heta
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    filter_upwards [hlim.eventually (eventually_lt_nhds heta)] with n hn
    intro y hy v
    have hh := (hcmp n).2.2.1 y hy v
    have hg := metric_inner_self_nonneg (H n) y v
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1 - eta ≤ 1 - 1 / ((n : ℝ) + 2)) hg).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right (by linarith : 1 + 1 / ((n : ℝ) + 2) ≤ 1 + eta) hg)⟩
  obtain ⟨j, hj, P, hpath, tau, htau, S, C, hS, hterminal, hsec, hscalar, hbase, r, hr,
    hK, hcapture, hdist⟩ := hflow eps heps hle sigma hsigma Phi hPhi Y W H x B R hR
      (fun n => (hcmp n).2.1) hBbase (fun n => by
        rw [← hBbase]
        exact (hcmp n).2.2.2.1) hBconv
  refine ⟨j, k ∘ j, hj, hk.comp hj, fun n => hq (j n), ?_⟩
  dsimp only
  refine ⟨hratio.comp hj.tendsto_atTop, P, hpath, tau, htau, S, C, hS, hterminal,
    hsec, hscalar, hbase, r, hr, hK, hcapture, hdist⟩

theorem exists_local_backward_limit_on_normalized_end {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      ∀ f : ℕ → ℕ, StrictMono f →
      ∀ L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∀ maps : Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f,
      ∀ conv : Convergence.MetricConvergenceData maps,
      (∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) →
      (∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
        ∀ y ∈ maps.source i, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
          (1 - eta) * L.metric.inner y v v ≤
            ((X.term (f i)).S.metric 0).inner (maps.partialDiffeomorph i y)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v) ∧
          ((X.term (f i)).S.metric 0).inner (maps.partialDiffeomorph i y)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v) ≤
            (1 + eta) * L.metric.inner y v v) →
      ∀ W : TopologicalSpace.Opens L.M, ∀ hW : PathConnectedSpace W,
      let _ : PathConnectedSpace W := hW
      let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
      let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
      ∀ q0 : UniformSpace.Completion W, ∀ d : ℝ, 0 < d →
        IsCompact (Metric.closedBall q0 d) →
        Metric.closedBall q0 d ⊆ insert q0 (range (fun x : W => (x : UniformSpace.Completion W))) →
      ∀ x : ℕ → W, Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 q0) →
        Tendsto (fun n => metricScalarAt L.metric (x n : L.M)) atTop atTop →
        (∀ᶠ n in atTop, 196 < metricScalarAt L.metric (x n : L.M) *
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
  obtain ⟨epsFlow, hepsFlow, hflow⟩ := exists_terminal_rescaled_local_backward_limit.{u} hkappa
  obtain ⟨epsEnd, a, tau0, C0, hepsEnd, ha, _, _, _, hend⟩ :=
    exists_parabolic_curvature_bound_on_normalized_end.{u}
  refine ⟨min epsFlow epsEnd, lt_min hepsFlow hepsEnd, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X f hf L maps conv hcanonical hcomp W hW
  let _ : PathConnectedSpace W := hW
  dsimp only
  let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
  let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
  intro q0 d hd hKd hcover x hx hQ hquant
  have hbuffer := hend eps heps (hle.trans (min_le_right _ _)) sigma hsigma Phi hPhi X f hf
    L maps conv hcanonical hcomp W hW hd hKd hcover x hx hQ hquant
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hbuffer.and (hQ.eventually_ge_atTop 2))
  let x' := fun n : ℕ => x (n + N0)
  have hQ' (n : ℕ) : 2 ≤ metricScalarAt L.metric (x' n : L.M) :=
    (hN0 (n + N0) (by omega)).2
  have hK' (n : ℕ) : IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x' n)
      (4 * (2 * a) / Real.sqrt (metricScalarAt L.metric (x' n : L.M)))) := by
    simpa only [x', show (4 : ℝ) * (2 * a) = 8 * a by ring] using
      (hN0 (n + N0) (by omega)).1.2.1
  obtain ⟨j, k, hj, hk, hq, hratio, P, hpath, tau, htau, S, C, hS, hterminal, hsec,
    hscalar, hbase, r, hr, hK, hcapture, hdist⟩ :=
    hflow eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi X f hf L maps conv
      hcanonical W x' (2 * a) (by positivity) hQ' hK'
  refine ⟨fun n => j n + N0, k,
    (show StrictMono (fun n : ℕ => n + N0) from fun _ _ h => Nat.add_lt_add_right h N0).comp hj,
    hk, hq, ?_⟩
  dsimp only
  exact ⟨hratio, P, hpath, tau, htau, S, C, hS, hterminal, hsec, hscalar,
    hbase, r, hr, hK, hcapture, hdist⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
