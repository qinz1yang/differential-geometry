module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWindowVolume
public import DifferentialGeometry.Geometry.Neck.StandardCapWindowRadius
public import DifferentialGeometry.Geometry.Measure.BallComparison
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

variable {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N]
  {D : ℝ} (h : SmoothRiemannianMetric ThreeModel N)
  (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D → N)
  (hΦ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Φ) (hiΦ : Injective Φ)

private local instance : MeasurableSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
private local instance : BorelSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := ⟨rfl⟩
private local instance (V : TopologicalSpace.Opens DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : MeasurableSpace V := borel V
private local instance (V : TopologicalSpace.Opens DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : BorelSpace V := ⟨rfl⟩

variable [SigmaCompactSpace N]

include hΦ hiΦ in
theorem window_ball_volume_ge_of_metric_bounds
    (hmetric : ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖x.val‖ < D → ∀ v : TangentSpace ThreeModel x,
      (1 / 4 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤
        h.inner (Φ x) (mfderiv ThreeModel ThreeModel Φ x v)
          (mfderiv ThreeModel ThreeModel Φ x v) ∧
      h.inner (Φ x) (mfderiv ThreeModel ThreeModel Φ x v)
        (mfderiv ThreeModel ThreeModel Φ x v) ≤ 4 * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v)
    (p : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) {r : ℝ} (hr : 0 < r) (hmargin : ‖p.val‖ + r < D) :
    ENNReal.ofReal (1 / 8 : ℝ) *
      riemannianVolumeMeasure ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace DifferentialGeometry.Geometry.Neck.metric (Metric.closedBall p.val (r / 4)) ≤
    riemannianVolumeMeasure ThreeModel N h (riemannianBallOf h (Φ p) r) := by
  let U := DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D
  let g : SmoothRiemannianMetric ThreeModel U := DifferentialGeometry.Geometry.Neck.metric.restrictOpen U
  let S : Set U := {x | dist x.val p.val ≤ r / 4}
  let : Fact (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  have hS : MeasurableSet S :=
    (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const).measurableSet
  have hcomp : ∀ x ∈ S, ∀ v : TangentSpace ThreeModel x,
      g.inner x v v ≤ 4 * h.inner (Φ x) (mfderiv ThreeModel ThreeModel Φ x v)
        (mfderiv ThreeModel ThreeModel Φ x v) := by
    intro x hx v
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    have hxr : dist x.val p.val ≤ r / 4 := hx
    have hxnorm : ‖x.val‖ < D := by
      have hn := norm_le_norm_sub_add x.val p.val
      rw [← dist_eq_norm] at hn
      linarith
    have hl := (hmetric x hxnorm v).1
    nlinarith
  have hvolimg := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_ge_of_inner_le
    g h hΦ hiΦ hS hcomp
  have himageU : Metric.closedBall p.val (r / 4) ⊆ U := by
    intro x hx
    change ‖x‖ < D + 1
    have hxr : dist x p.val ≤ r / 4 := by
      simpa only [Metric.mem_closedBall] using hx
    have hn := norm_le_norm_sub_add x p.val
    rw [← dist_eq_norm] at hn
    linarith
  have hvol : riemannianVolumeMeasure ThreeModel U g S =
      riemannianVolumeMeasure ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace DifferentialGeometry.Geometry.Neck.metric (Metric.closedBall p.val (r / 4)) :=
    DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
      DifferentialGeometry.Geometry.Neck.metric U Metric.isClosed_closedBall.measurableSet himageU
  have hstd : euclideanMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  have hsource : riemannianClosedBallOf
      (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p.val (r / 2) ⊆ U := by
    intro x hx
    change ‖x‖ < D + 1
    have hxr : dist x p.val ≤ r / 2 := by
      have h := hx
      change riemannianEDistOf
        (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p.val x ≤
          ENNReal.ofReal (r / 2) at h
      rw [DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist, dist_comm] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ r / 2)).mp h
    have hn := norm_le_norm_sub_add x p.val
    rw [← dist_eq_norm] at hn
    linarith
  have hupper : ∀ x : U,
      x.val ∈ riemannianClosedBallOf
        (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p.val (r / 2) →
      ∀ v : TangentSpace ThreeModel x,
        h.inner (Φ x) (mfderiv ThreeModel ThreeModel Φ x v)
          (mfderiv ThreeModel ThreeModel Φ x v) ≤
          (2 : ℝ) ^ 2 * (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).inner
            x.val v v := by
    intro x hx v
    have hxr : dist x.val p.val ≤ r / 2 := by
      have h := hx
      change riemannianEDistOf
        (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p.val x.val ≤
          ENNReal.ofReal (r / 2) at h
      rw [DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist, dist_comm] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ r / 2)).mp h
    have hxnorm : ‖x.val‖ < D := by
      have hn := norm_le_norm_sub_add x.val p.val
      rw [← dist_eq_norm] at hn
      linarith
    have hu := (hmetric x hxnorm v).2
    have hm : DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤
        (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).inner x.val v v := by
      have h2 : (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).inner
          x.val v v = ‖(show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from v)‖ ^ 2 := by
        rw [← hstd]
        rw [euclideanMetric_inner (x := (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
          (v := (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from v)) (w := (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from v))]
        exact real_inner_self_eq_norm_sq (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from v)
      rw [h2]
      exact DifferentialGeometry.Geometry.Neck.metric_inner_le x.val (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from v)
    nlinarith [hu, hm]
  have hsub := DifferentialGeometry.Geometry.Comparison.image_closedBall_subset_ball_of_metric_upper_on_opens
    (g := h) (h := DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) U Φ hΦ hiΦ p
    (r := r / 4) (R := r / 2) (L := 2) (c := 3)
    (by positivity) (by linarith) (by norm_num) (by norm_num) hsource hupper
  have hSsub : S ⊆ {x : U | x.val ∈ riemannianClosedBallOf
      (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p.val (r / 4)} := by
    intro x hx
    change riemannianEDistOf
      (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p.val x.val ≤
        ENNReal.ofReal (r / 4)
    rw [DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal hx
  have himage : Φ '' S ⊆ riemannianBallOf h (Φ p) r := by
    calc
      Φ '' S ⊆ Φ '' {x : U | x.val ∈ riemannianClosedBallOf
          (DifferentialGeometry.Geometry.standardEuclideanMetric DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) p.val (r / 4)} :=
        Set.image_mono hSsub
      _ ⊆ riemannianBallOf h (Φ p) (3 * (r / 4)) := hsub
      _ ⊆ riemannianBallOf h (Φ p) r := riemannianBallOf_mono h (Φ p) (by nlinarith)
  calc
    ENNReal.ofReal (1 / 8 : ℝ) *
        riemannianVolumeMeasure ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace DifferentialGeometry.Geometry.Neck.metric (Metric.closedBall p.val (r / 4)) =
        ENNReal.ofReal (1 / 8 : ℝ) * riemannianVolumeMeasure ThreeModel U g S := by
      rw [← hvol]
    _ ≤ riemannianVolumeMeasure ThreeModel N h (Φ '' S) := hvolimg
    _ ≤ riemannianVolumeMeasure ThreeModel N h (riemannianBallOf h (Φ p) r) := measure_mono himage

theorem exists_uniform_scaled_window_ball_volume_lower (R₀ : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
        [IsManifold ThreeModel ∞ N] [T2Space N] [SigmaCompactSpace N]
        {D : ℝ} (g : SmoothRiemannianMetric ThreeModel N)
        (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D → N),
      IsSmoothEmbedding ThreeModel ThreeModel ∞ Φ →
      ∀ (q : ℝ) (hq : 0 < q),
      (∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖x.val‖ < D → ∀ v : TangentSpace ThreeModel x,
        (1 / 4 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤
          (scaleMetric q hq g).inner (Φ x) (mfderiv ThreeModel ThreeModel Φ x v)
            (mfderiv ThreeModel ThreeModel Φ x v) ∧
        (scaleMetric q hq g).inner (Φ x) (mfderiv ThreeModel ThreeModel Φ x v)
          (mfderiv ThreeModel ThreeModel Φ x v) ≤ 4 * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) →
      ∀ p : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖p.val‖ ≤ R₀ →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ‖p.val‖ + r < D →
        ENNReal.ofReal κ * ENNReal.ofReal (r / Real.sqrt q) ^ 3 ≤
          riemannianVolumeMeasure ThreeModel N g
            (riemannianBallOf g (Φ p) (r / Real.sqrt q)) := by
  obtain ⟨ν, hν, hvol⟩ := DifferentialGeometry.Geometry.Neck.exists_uniform_coordinate_ball_volume_lower R₀
  refine ⟨ν / 8, by positivity, ?_⟩
  intro N _ _ _ _ _ D g Φ hemb q hq hmetric p hp r hr hr1 hmargin
  have hlocal : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Φ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Φ
      hemb.contMDiff (fun x => (hemb.isImmersion.isImmersionAt x).mfderiv_injective (by decide)) rfl
  have hv := (mul_le_mul' (le_rfl : ENNReal.ofReal (1 / 8 : ℝ) ≤ _)
    (hvol p.val hp r hr hr1)).trans
      (window_ball_volume_ge_of_metric_bounds (scaleMetric q hq g) Φ hlocal
        hemb.isEmbedding.injective hmetric p hr hmargin)
  have hv' : ENNReal.ofReal (ν / 8) * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure ThreeModel N (scaleMetric q hq g)
        (riemannianBallOf (scaleMetric q hq g) (Φ p) r) := by
    have he : ENNReal.ofReal (ν / 8) * ENNReal.ofReal r ^ 3 =
        ENNReal.ofReal (1 / 8 : ℝ) * (ENNReal.ofReal ν * ENNReal.ofReal r ^ 3) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      congr 2
      ring
    exact he.trans_le hv
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have heq : Real.sqrt q * (r / Real.sqrt q) = r := by field_simp
  have hball := riemannianBallOf_scaleMetric q hq g (Φ p) (r / Real.sqrt q)
  rw [heq] at hball
  rw [hball, volume_scale_apply] at hv'
  rw [show Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]] at hv'
  have hc : ENNReal.ofReal (Real.sqrt q) ^ 3 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hs)
  have hct : ENNReal.ofReal (Real.sqrt q) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_right hc hct).mp
  calc
    ENNReal.ofReal (Real.sqrt q) ^ 3 *
        (ENNReal.ofReal (ν / 8) * ENNReal.ofReal (r / Real.sqrt q) ^ 3)
      = ENNReal.ofReal (ν / 8) * ENNReal.ofReal r ^ 3 := by
          rw [mul_left_comm, ← mul_pow,
            ← ENNReal.ofReal_mul hs.le, heq]
    _ ≤ _ := hv'

theorem exists_uniform_nearby_scaled_window_ball_volume_lower (R₁ : ℝ) (hR₁ : 0 < R₁) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
        [IsManifold ThreeModel ∞ N] [T2Space N] [SigmaCompactSpace N]
        {D : ℝ} (g : SmoothRiemannianMetric ThreeModel N)
        (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D → N),
      IsSmoothEmbedding ThreeModel ThreeModel ∞ Φ →
      ∀ (q Q C : ℝ) (hq : 0 < q), 0 < Q → 0 < C → q ≤ C * Q →
      (∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖x.val‖ < D → ∀ v : TangentSpace ThreeModel x,
        (1 / 4 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤
          (scaleMetric q hq g).inner (Φ x) (mfderiv ThreeModel ThreeModel Φ x v)
            (mfderiv ThreeModel ThreeModel Φ x v) ∧
        (scaleMetric q hq g).inner (Φ x) (mfderiv ThreeModel ThreeModel Φ x v)
          (mfderiv ThreeModel ThreeModel Φ x v) ≤ 4 * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) →
      R₁ + 1 < D →
      ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (y : N) (d : ℝ), 0 ≤ d →
      riemannianEDistOf g (Φ u) y ≤ ENNReal.ofReal (d / Real.sqrt Q) →
      2 * ‖u.val‖ + d * Real.sqrt C < R₁ / 2 →
      ∀ a : ℝ, 0 < a → a * Real.sqrt C ≤ 1 →
        ENNReal.ofReal κ * ENNReal.ofReal (a / Real.sqrt Q) ^ 3 ≤
          riemannianVolumeMeasure ThreeModel N g (riemannianBallOf g y (a / Real.sqrt Q)) := by
  obtain ⟨κ, hκ, hvolume⟩ := exists_uniform_scaled_window_ball_volume_lower R₁
  refine ⟨κ, hκ, ?_⟩
  intro N _ _ _ _ _ D g Φ hemb q Q C hq hQ hC hscale hmetric hmargin u y d hd hnear hreserve a ha hsmall
  have hlocal : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Φ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Φ
      hemb.contMDiff (fun x => (hemb.isImmersion.isImmersionAt x).mfderiv_injective (by decide)) rfl
  have hnorm : ‖u.val‖ < R₁ := by
    nlinarith [norm_nonneg u.val, mul_nonneg hd (Real.sqrt_nonneg C)]
  obtain ⟨⟨v, hv, hvy⟩, _⟩ :=
    DifferentialGeometry.Geometry.Neck.window_exists_preimage_and_ball_subset_image_of_scaled_metric_bounds
      g (D := D) (R₀ := ‖u.val‖) (R₁ := R₁) (R₂ := R₁)
      (L := 2) (U := 2) (q := q) (Q := Q) (C := C) (d := d) (r := 0)
      hR₁ le_rfl (by linarith) (by norm_num) (by norm_num) hq hQ hC hscale hd le_rfl
      Φ hlocal hemb.isEmbedding.injective
      (by intro x hx v; have h := (hmetric x (hx.trans_lt (by linarith)) v).1; nlinarith)
      (by intro x hx v; have h := (hmetric x (hx.trans_lt (by linarith)) v).2; nlinarith)
      u le_rfl hnorm y hnear hreserve (by simpa only [add_zero] using hreserve.le)
  let r := a * (Real.sqrt q / Real.sqrt Q)
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hratio : Real.sqrt q / Real.sqrt Q ≤ Real.sqrt C := by
    apply (div_le_iff₀ hsQ).mpr
    calc
      Real.sqrt q ≤ Real.sqrt (C * Q) := Real.sqrt_le_sqrt hscale
      _ = Real.sqrt C * Real.sqrt Q := Real.sqrt_mul hC.le Q
  have hr : 0 < r := mul_pos ha (div_pos hsq hsQ)
  have hr1 : r ≤ 1 := (mul_le_mul_of_nonneg_left hratio ha.le).trans hsmall
  have hrD : ‖v.val‖ + r < D := (add_le_add hv hr1).trans_lt hmargin
  have hphysical : r / Real.sqrt q = a / Real.sqrt Q := by
    dsimp only [r]
    field_simp
  have hvol := hvolume g Φ hemb q hq hmetric v hv r hr hr1 hrD
  simpa only [hvy, hphysical] using hvol

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
