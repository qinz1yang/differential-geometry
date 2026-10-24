import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Measure.MetricComparison
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
import DifferentialGeometry.Geometry.Metric.OpenRestrictionVolume
import DifferentialGeometry.Topology.SigmaCompactOpen

set_option autoImplicit false
noncomputable section

open Set Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_ball_le_of_inner_bounds
    (g h : SmoothRiemannianMetric I M) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (p : M) (r : ℝ)
    (hlower : ∀ x ∈ riemannianBallOf g p r, ∀ v : TangentSpace I x,
      g.inner x v v ≤ C * h.inner x v v)
    (hupper : ∀ x : M, ∀ v : TangentSpace I x,
      h.inner x v v ≤ D * g.inner x v v) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p r) ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M h (riemannianBallOf h p (Real.sqrt D * r)) := by
  have hmeas : MeasurableSet (riemannianBallOf g p r) :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g p)
      continuous_const).measurableSet
  have hsub : riemannianBallOf g p r ⊆ riemannianBallOf h p (Real.sqrt D * r) := by
    intro x hx
    change riemannianEDistOf h p x < ENNReal.ofReal (Real.sqrt D * r)
    have hdist := edistOf_le_of_quad g h hD hupper p x
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg D)]
    exact hdist.trans_lt ((ENNReal.mul_lt_mul_iff_right
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hD)))
      ENNReal.ofReal_ne_top).mpr hx)
  exact (riemannianVolumeMeasure_apply_le_of_inner_le h g hC hmeas hlower).trans
    (mul_le_mul' le_rfl (measure_mono hsub))

section

theorem riemannianVolumeMeasure_ball_ge_scaleMetric_iff
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (p : M) (r : ℝ) (κ : ℝ≥0∞) :
    κ * ENNReal.ofReal (Real.sqrt c * r) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M (scaleMetric c hc g)
        (riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c * r)) ↔
    κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  rw [riemannianBallOf_scaleMetric, volume_scale_apply,
    ENNReal.ofReal_mul (Real.sqrt_nonneg c), mul_pow]
  rw [← mul_assoc, mul_comm κ, mul_assoc]
  exact ENNReal.mul_le_mul_iff_right
    (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc))))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

end

section ImageComparison

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace N]

theorem riemannianVolumeMeasure_image_ge_of_inner_le
    [Fact (Module.finrank ℝ E = 3)]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Function.Injective f)
    {S : Set M} (hS : MeasurableSet S)
    (hcomp : ∀ x ∈ S, ∀ v : TangentSpace I x,
      g.inner x v v ≤ 4 * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v)) :
    ENNReal.ofReal (1 / 8 : ℝ) * riemannianVolumeMeasure I M g S ≤
      riemannianVolumeMeasure J N h (f '' S) := by
  let hp := DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph h f hf hinj
  have hcomp' : ∀ x ∈ S, ∀ v : TangentSpace I x,
      g.inner x v v ≤ 4 * hp.inner x v v := by
    intro x hx v
    rw [DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner]
    exact hcomp x hx v
  have hvol := riemannianVolumeMeasure_apply_le_of_inner_le hp g
    (by norm_num : (0 : ℝ) < 4) hS hcomp'
  have hdim : Module.finrank ℝ E = 3 := Fact.out
  have hsqrt : ENNReal.ofReal (Real.sqrt (4 ^ Module.finrank ℝ E)) = (8 : ℝ≥0∞) := by
    rw [hdim]
    norm_num
  rw [hsqrt] at hvol
  have hvol' : riemannianVolumeMeasure I M g S ≤
      ENNReal.ofReal (8 : ℝ) * riemannianVolumeMeasure I M hp S := by
    simpa using hvol
  have hle : ENNReal.ofReal (1 / 8 : ℝ) * riemannianVolumeMeasure I M g S ≤
      riemannianVolumeMeasure I M hp S := by
    calc
      ENNReal.ofReal (1 / 8 : ℝ) * riemannianVolumeMeasure I M g S ≤
          ENNReal.ofReal (1 / 8 : ℝ) *
            (ENNReal.ofReal (8 : ℝ) * riemannianVolumeMeasure I M hp S) :=
        mul_le_mul' le_rfl hvol'
      _ = riemannianVolumeMeasure I M hp S := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
        norm_num
  rwa [riemannianVolumeMeasure_image_eq_of_injective_local_isometry hp h f hf hinj
    (fun x v w => DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner h f hf hinj x v w) hS] at hle

end ImageComparison

section UniformBallLower

theorem exists_uniform_ball_volume_lower_of_quasi_isometry (R0 : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {N : Type*} [TopologicalSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N]
        [T2Space N] [SigmaCompactSpace N]
        (h : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N)
        (D : ℝ) (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))),
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (D + 1) ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))) →
        (Φ : U → N) →
        IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ →
        Function.Injective Φ →
        (∀ x : U, ‖(x : EuclideanSpace ℝ (Fin 3))‖ < D →
          ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
            (1 / 4 : ℝ) * (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))).inner
                (x : EuclideanSpace ℝ (Fin 3)) v v ≤
              h.inner (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
                𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ x v)
                (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
                  𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ x v) ∧
            h.inner (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
                𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ x v)
                (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
                  𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ x v) ≤
              4 * (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))).inner
                (x : EuclideanSpace ℝ (Fin 3)) v v) →
        ∀ p : U, ‖(p : EuclideanSpace ℝ (Fin 3))‖ ≤ R0 →
          ∀ r : ℝ, 0 < r → r ≤ 1 → ‖(p : EuclideanSpace ℝ (Fin 3))‖ + r < D →
            ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
              riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N h
                (riemannianBallOf h (Φ p) r) := by
  refine ⟨Real.pi / 384, by positivity, ?_⟩
  intro N _ _ _ _ _ h D U hUball Φ hΦ hiΦ hmetric p hp r hr hr1 hmargin
  let g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) U :=
    (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))).restrictOpen U
  have hmetric_eq : euclideanMetric (E := EuclideanSpace ℝ (Fin 3)) =
      DifferentialGeometry.Geometry.standardEuclideanMetric (EuclideanSpace ℝ (Fin 3)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  have hdist : ∀ x y : EuclideanSpace ℝ (Fin 3),
      riemannianEDistOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) x y = edist x y := by
    intro x y
    rw [hmetric_eq]
    exact DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric x y
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨by simp⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _
  let : BorelSpace (EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩
  have hsource : riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
      (p : EuclideanSpace ℝ (Fin 3)) (r / 2) ⊆ U := by
    intro x hx
    apply hUball
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : dist x (p : EuclideanSpace ℝ (Fin 3)) ≤ r / 2 := by
      have h := hx
      change riemannianEDistOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (p : EuclideanSpace ℝ (Fin 3)) x ≤ ENNReal.ofReal (r / 2) at h
      rw [hdist, edist_dist, dist_comm] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ r / 2)).mp h
    have hn := norm_le_norm_sub_add x (p : EuclideanSpace ℝ (Fin 3))
    rw [← dist_eq_norm] at hn
    linarith
  have hupper : ∀ x : U,
      (x : EuclideanSpace ℝ (Fin 3)) ∈
        riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
          (p : EuclideanSpace ℝ (Fin 3)) (r / 2) →
      ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
        h.inner (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ x v) ≤
          (2 : ℝ) ^ 2 * (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))).inner
            (x : EuclideanSpace ℝ (Fin 3)) v v := by
    intro x hx v
    have hx' : dist (x : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) ≤ r / 2 := by
      have h := hx
      change riemannianEDistOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (p : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) ≤
          ENNReal.ofReal (r / 2) at h
      rw [hdist, edist_dist, dist_comm] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ r / 2)).mp h
    have hxnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < D := by
      have hn := norm_le_norm_sub_add (x : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3))
      rw [← dist_eq_norm] at hn
      linarith
    have hu := (hmetric x hxnorm v).2
    nlinarith
  have hsub : Φ '' {x : U | (x : EuclideanSpace ℝ (Fin 3)) ∈
      riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (p : EuclideanSpace ℝ (Fin 3)) (r / 4)} ⊆
      riemannianBallOf h (Φ p) (3 * (r / 4)) :=
    DifferentialGeometry.Geometry.Metric.image_closedBall_subset_ball_of_metric_upper_on_opens
      (g := h) (h := euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) U Φ hΦ hiΦ p
      (r := r / 4) (R := r / 2) (L := 2) (c := 3)
      (by positivity) (by linarith) (by norm_num) (by norm_num) hsource hupper
  let S : Set U := Metric.closedBall p (r / 4)
  have hclosed : IsClosed S := Metric.isClosed_closedBall
  have hS : MeasurableSet S := hclosed.measurableSet
  have hcomp : ∀ x ∈ S, ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
      g.inner x v v ≤ 4 * h.inner (Φ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ x v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ x v) := by
    intro x hx v
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    have hx' : dist (x : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) ≤ r / 4 := by
      simpa only [S, Metric.mem_closedBall, Subtype.dist_eq, dist_comm] using hx
    have hxnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < D := by
      have hn := norm_le_norm_sub_add (x : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3))
      rw [← dist_eq_norm] at hn
      linarith
    have hl := (hmetric x hxnorm v).1
    nlinarith
  have hvol := riemannianVolumeMeasure_image_ge_of_inner_le g h hΦ hiΦ hS hcomp
  have hvolS : riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) U g S =
      ENNReal.ofReal (Real.pi / 48) * ENNReal.ofReal r ^ 3 := by
    rw [DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_restrictOpen_apply]
    rw [riemannianVolumeMeasure_euclideanMetric]
    have hval : (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) '' S =
        Metric.closedBall (p : EuclideanSpace ℝ (Fin 3)) (r / 4) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa only [S, Metric.mem_closedBall, Subtype.dist_eq, dist_comm] using hx
      · intro hy
        have hyr : dist y (p : EuclideanSpace ℝ (Fin 3)) ≤ r / 4 := by
          simpa only [Metric.mem_closedBall, dist_comm] using hy
        have hyU : y ∈ U := by
          apply hUball
          rw [Metric.mem_ball, dist_zero_right]
          have hn := norm_le_norm_sub_add y (p : EuclideanSpace ℝ (Fin 3))
          rw [← dist_eq_norm] at hn
          linarith
        exact ⟨⟨y, hyU⟩, by simpa only [S, Metric.mem_closedBall, Subtype.dist_eq, dist_comm] using hy, rfl⟩
    rw [hval]
    rw [InnerProductSpace.volume_closedBall_of_dim_odd (E := EuclideanSpace ℝ (Fin 3)) (k := 1)
      (by simp)]
    norm_num [Nat.doubleFactorial]
    rw [show ENNReal.ofReal (Real.pi / 48) * ENNReal.ofReal r ^ 3 =
        ENNReal.ofReal (Real.pi / 48 * r ^ 3) by
      rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]]
    rw [show ENNReal.ofReal (r / 4) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) =
        ENNReal.ofReal ((r / 4) ^ 3 * (Real.pi * 4 / 3)) by
      rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ r / 4),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (r / 4) ^ 3)]]
    congr 1
    ring_nf
  have hSsub : S ⊆ {x : U | (x : EuclideanSpace ℝ (Fin 3)) ∈
      riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (p : EuclideanSpace ℝ (Fin 3)) (r / 4)} := by
    intro x hx
    have hx' : dist (x : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) ≤ r / 4 := by
      simpa only [S, Metric.mem_closedBall, Subtype.dist_eq, dist_comm] using hx
    change riemannianEDistOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
      (p : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) ≤ ENNReal.ofReal (r / 4)
    rw [hdist, edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal hx'
  have himage : Φ '' S ⊆ riemannianBallOf h (Φ p) r := by
    calc
      Φ '' S ⊆ Φ '' {x : U | (x : EuclideanSpace ℝ (Fin 3)) ∈
          riemannianClosedBallOf (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
            (p : EuclideanSpace ℝ (Fin 3)) (r / 4)} := Set.image_mono hSsub
      _ ⊆ riemannianBallOf h (Φ p) (3 * (r / 4)) := hsub
      _ ⊆ riemannianBallOf h (Φ p) r :=
        riemannianBallOf_mono h (Φ p) (by nlinarith)
  have hmain : ENNReal.ofReal (1 / 8 : ℝ) *
      (ENNReal.ofReal (Real.pi / 48) * ENNReal.ofReal r ^ 3) ≤
      riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N h (Φ '' S) := by
    rwa [hvolS] at hvol
  have hκ : ENNReal.ofReal (Real.pi / 384) * ENNReal.ofReal r ^ 3 =
      ENNReal.ofReal (1 / 8 : ℝ) *
        (ENNReal.ofReal (Real.pi / 48) * ENNReal.ofReal r ^ 3) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    congr 1
    ring_nf
  calc
    ENNReal.ofReal (Real.pi / 384) * ENNReal.ofReal r ^ 3 =
        ENNReal.ofReal (1 / 8 : ℝ) *
          (ENNReal.ofReal (Real.pi / 48) * ENNReal.ofReal r ^ 3) := hκ
    _ ≤ riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N h (Φ '' S) := hmain
    _ ≤ riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N h
        (riemannianBallOf h (Φ p) r) := measure_mono himage

end UniformBallLower

end DifferentialGeometry.Geometry.Measure
