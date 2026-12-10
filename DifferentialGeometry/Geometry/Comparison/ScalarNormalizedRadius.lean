module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Comparison.Toponogov.RescaledPointedSequence
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRmAlgebra
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

theorem scale_bounds_of_scalar_bounds_of_local_pullback
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : M → N) (hΦ : IsLocalDiffeomorph I J ∞ Φ) {q C : ℝ} (hq : 0 < q)
    (hmetric : g = localPullMetric (scaleMetric q hq h) Φ hΦ) (u : M)
    (hlower : 1 / 2 < metricScalarAt g u) (hupper : metricScalarAt g u < C) :
    0 < metricScalarAt h (Φ u) ∧
      metricScalarAt h (Φ u) / C < q ∧ q < 2 * metricScalarAt h (Φ u) := by
  have hscalar : metricScalarAt g u = metricScalarAt h (Φ u) / q := by
    rw [hmetric, metricScalarAt_localPull, metricScalarAt_scaleMetric]
    ring
  have hC : 0 < C := by linarith
  rw [hscalar] at hlower hupper
  have hlo := (lt_div_iff₀ hq).mp hlower
  have hup := (div_lt_iff₀ hq).mp hupper
  refine ⟨by linarith, (div_lt_iff₀ hC).mpr ?_, ?_⟩
  · nlinarith
  · linarith

end DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Comparison

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

theorem scalar_normalized_image_ball_of_local_pullback
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : M → N) (hΦ : IsLocalDiffeomorph I J ∞ Φ) {q C R : ℝ}
    (hq : 0 < q) (hR : 0 < R)
    (hmetric : ∀ x (v w : TangentSpace I x),
      g.inner x v w = q * h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    (tip u : M) (K : Set M)
    (hlower : 1 / 2 < metricScalarAt g u) (hupper : metricScalarAt g u < C)
    (hpoint : riemannianEDistOf (scaleMetric q hq h) (Φ tip) (Φ u) ≤ ENNReal.ofReal (2 * R))
    (hK : ∀ x ∈ K,
      riemannianEDistOf (scaleMetric q hq h) (Φ tip) (Φ x) ≤ ENNReal.ofReal (2 * R)) :
    ∃ hS : 0 < metricScalarAt h (Φ u),
      metricScalarAt h (Φ u) / C < q ∧ q < 2 * metricScalarAt h (Φ u) ∧
      Φ '' K ⊆ riemannianBallOf (scaleMetric (metricScalarAt h (Φ u)) hS h) (Φ u)
        (4 * R * Real.sqrt C) := by
  have heq : g = localPullMetric (scaleMetric q hq h) Φ hΦ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner, scaleMetric_inner]
    exact hmetric x v w
  obtain ⟨hS, hscale, htwo⟩ := scale_bounds_of_scalar_bounds_of_local_pullback
    g h Φ hΦ hq heq u hlower hupper
  refine ⟨hS, hscale, htwo, ?_⟩
  have hratio : metricScalarAt h (Φ u) / q < C := by
    have hscalar : metricScalarAt g u = metricScalarAt h (Φ u) / q := by
      rw [heq, metricScalarAt_localPull, metricScalarAt_scaleMetric]
      ring
    rwa [hscalar] at hupper
  apply Geometry.Metric.subset_ball_of_scaled_tip_distance_bounds h (Φ tip) (Φ u) (Φ '' K)
    hq hS hR hratio hpoint
  rintro _ ⟨x, hx, rfl⟩
  exact hK x hx

end DifferentialGeometry.Geometry.Comparison


namespace DifferentialGeometry.Geometry.Comparison

open _root_.Bundle Filter _root_.Manifold MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem staticScalarNormalized_rmNormSq_le
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (hnonneg : ∀ z, 0 ≤ metricScalarAt (I := I) g z)
    (x : ℕ → M) (hQ : ∀ i, 0 < metricScalarAt (I := I) g (x i))
    (i : ℕ) (r : ℝ)
    (hlocal : ∀ z, (riemannianEDistOf (I := I) g z (x i)).toReal < r →
      metricScalarAt (I := I) g z ≤ 4 * metricScalarAt (I := I) g (x i))
    (z : M)
    (hz : (riemannianEDistOf (I := I)
      ((Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x
        (fun j => Real.sqrt (metricScalarAt (I := I) g (x j)))
        (fun j => Real.sqrt_pos.mpr (hQ j))).obj i).metric z (x i)).toReal <
      r * Real.sqrt (metricScalarAt (I := I) g (x i))) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
      ((Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x
        (fun j => Real.sqrt (metricScalarAt (I := I) g (x j)))
        (fun j => Real.sqrt_pos.mpr (hQ j))).obj i).metric z 4
      (metricRm04At (I := I)
        ((Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x
          (fun j => Real.sqrt (metricScalarAt (I := I) g (x j)))
          (fun j => Real.sqrt_pos.mpr (hQ j))).obj i).metric z) ≤ 16 := by
  rw [Geometry.Comparison.Toponogov.spatialRescaledPointedSeq_dist, mul_comm r] at hz
  have hz0 := (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr (hQ i))).mp hz
  have hscalar := hlocal z hz0
  rw [metricRm_normSq_eq_scalar_sq_of_finrank_two _ hdim]
  change metricScalarAt (I := I)
    (scaleMetric (Real.sqrt (metricScalarAt (I := I) g (x i)) ^ 2)
      (sq_pos_of_pos (Real.sqrt_pos.mpr (hQ i))) g) z ^ 2 ≤ 16
  rw [metricScalarAt_scaleMetric, Real.sq_sqrt (hQ i).le]
  have hlo : 0 ≤ (metricScalarAt (I := I) g (x i))⁻¹ * metricScalarAt (I := I) g z :=
    mul_nonneg (inv_nonneg.mpr (hQ i).le) (hnonneg z)
  have hhi : (metricScalarAt (I := I) g (x i))⁻¹ * metricScalarAt (I := I) g z ≤ 4 := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (hQ i)).mpr (by nlinarith)
  nlinarith

theorem staticScalarNormalized_smallBall_volume
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (hnonneg : ∀ z, 0 ≤ metricScalarAt (I := I) g z)
    (kappa : ℝ)
    (hnc : ∀ (p : M) (rho : ℝ), 0 < rho →
      (∀ z ∈ riemannianBallOf (I := I) g p rho,
        rho ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g z 4
          (metricRm04At (I := I) g z) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal rho ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf (I := I) g p rho))
    (x : ℕ → M) (hQ : ∀ i, 0 < metricScalarAt (I := I) g (x i))
    (i : ℕ) (r : ℝ)
    (hlocal : ∀ z, (riemannianEDistOf (I := I) g z (x i)).toReal < r →
      metricScalarAt (I := I) g z ≤ 4 * metricScalarAt (I := I) g (x i))
    (hlarge : 1 / 2 < r * Real.sqrt (metricScalarAt (I := I) g (x i)))
    {s : ℝ} (hs : 0 < s) (hsHalf : s ≤ 1 / 2) :
    ENNReal.ofReal kappa * ENNReal.ofReal s ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := M)
        ((Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x
          (fun j => Real.sqrt (metricScalarAt (I := I) g (x j)))
          (fun j => Real.sqrt_pos.mpr (hQ j))).obj i).metric
        (riemannianBallOf (I := I)
          ((Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x
            (fun j => Real.sqrt (metricScalarAt (I := I) g (x j)))
            (fun j => Real.sqrt_pos.mpr (hQ j))).obj i).metric (x i) s) := by
  let Q := metricScalarAt (I := I) g (x i)
  let a := Real.sqrt Q
  let u := s / a
  have hQpos : 0 < Q := hQ i
  have ha : 0 < a := Real.sqrt_pos.mpr hQpos
  have hu : 0 < u := div_pos hs ha
  have hur : u < r := (div_lt_iff₀ ha).mpr (hsHalf.trans_lt hlarge)
  have hcontrol : ∀ z ∈ riemannianBallOf (I := I) g (x i) u,
      u ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g z 4
        (metricRm04At (I := I) g z) ≤ 1 := by
    intro z hz
    have hdist : (riemannianEDistOf (I := I) g z (x i)).toReal < u := by
      rw [riemannianEDistOf_comm g z (x i)]
      exact ENNReal.toReal_lt_of_lt_ofReal hz
    have hR := hlocal z (hdist.trans hur)
    have hR0 := hnonneg z
    have hsq : metricScalarAt (I := I) g z ^ 2 ≤ 16 * Q ^ 2 := by
      dsimp [Q]
      nlinarith
    have ha4 : a ^ 4 = Q ^ 2 := by
      calc
        a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ = Q ^ 2 := by rw [Real.sq_sqrt hQpos.le]
    have hcancel : u ^ 4 * (16 * Q ^ 2) = 16 * s ^ 4 := by
      dsimp [u]
      rw [div_pow, ha4]
      field_simp [hQpos.ne']
    have hmul := mul_le_mul_of_nonneg_left hsq (pow_nonneg hu.le 4)
    rw [hcancel] at hmul
    have hpow := pow_le_pow_left₀ hs.le hsHalf 4
    rw [metricRm_normSq_eq_scalar_sq_of_finrank_two g hdim]
    nlinarith
  have hvol := hnc (x i) u hu hcontrol
  have hau : a * u = s := by dsimp [u]; field_simp
  have hball : riemannianBallOf (I := I) (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g)
      (x i) s = riemannianBallOf (I := I) g (x i) u := by
    have h := DifferentialGeometry.riemannianBallOf_scaleMetric (a ^ 2) (sq_pos_of_pos ha) g (x i) u
    rw [Real.sqrt_sq ha.le, hau] at h
    exact h
  change ENNReal.ofReal kappa * ENNReal.ofReal s ^ Module.finrank ℝ E ≤
    riemannianVolumeMeasure (I := I) (M := M) (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g)
      (riemannianBallOf (I := I) (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) (x i) s)
  rw [hball, volume_scale_apply, Real.sqrt_sq ha.le]
  have hprod : ENNReal.ofReal s = ENNReal.ofReal a * ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_mul ha.le, hau]
  calc
    ENNReal.ofReal kappa * ENNReal.ofReal s ^ Module.finrank ℝ E =
        ENNReal.ofReal a ^ Module.finrank ℝ E *
          (ENNReal.ofReal kappa * ENNReal.ofReal u ^ Module.finrank ℝ E) := by
      rw [hprod, mul_pow]
      ac_rfl
    _ ≤ _ := mul_le_mul_right hvol _

end DifferentialGeometry.Geometry.Comparison
