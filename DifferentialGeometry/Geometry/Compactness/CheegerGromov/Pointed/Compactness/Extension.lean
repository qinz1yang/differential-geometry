module

public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.MetricLocality
public import DifferentialGeometry.Geometry.Measure.BallMetricLocality

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry

open Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem exists_uniform_injectivity_of_complete_metric_extension
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ iota : ℝ, 0 < iota ∧
      ∀ (P : PointedRiemannianManifold.{u, uE, uH} I)
        (g' : SmoothRiemannianMetric I P.M) (U : Set P.M),
        RiemannianMetricComplete g' → IsOpen U →
        ∀ {r a R C : ℝ}, 0 ≤ r → 0 < a → r + a ≤ R → a ^ 4 * C ^ 2 ≤ 1 →
          riemannianClosedBallOf P.metric P.basepoint R ⊆ U →
          (∀ z ∈ U, g'.inner z = P.metric.inner z) →
          (∀ z (v : TangentSpace I z), P.metric.inner z v v ≤ g'.inner z v v) →
          (∀ z ∈ riemannianClosedBallOf P.metric P.basepoint R,
            CurvatureOperator.Derivatives.curvDerivNorm 0 P.metric z ≤ C) →
          (∀ x ∈ riemannianClosedBallOf P.metric P.basepoint r,
            ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
              riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric x a)) →
          ∀ x ∈ riemannianClosedBallOf P.metric P.basepoint r,
            Bounds.HasInjRadiusAt { P with metric := g' } x (iota * a) := by
  obtain ⟨iota, hiota, hinj⟩ :=
    Comparison.CheegerGromovTaylor.InjectivityRadius.local_metric_injectivity
      (I := I) hκ
  refine ⟨iota, hiota, ?_⟩
  intro P g' U hcomplete hU r a R C hr ha hra hac hRU hsame hmono hcurv hvol x hx
  have heq : ∀ z ∈ riemannianClosedBallOf P.metric P.basepoint R,
      g'.inner z = P.metric.inner z := fun z hz => hsame z (hRU hz)
  have hvol' : ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I P.M g' (riemannianBallOf g' x a) := by
    rw [DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_ball_eq_of_eqOn_outer_closedBall
      P.metric g' hr ha.le hra hx heq hmono]
    exact hvol x hx
  have hcontrol : ∀ y ∈ riemannianBallOf g' x a,
      a ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g' y 4 (metricRm04At g' y) ≤ 1 := by
    intro y hy
    rw [riemannianBallOf_eq_of_eqOn_outer_closedBall
      P.metric g' hr ha.le hra hx heq hmono] at hy
    have hyR : y ∈ riemannianClosedBallOf P.metric P.basepoint R :=
      riemannianClosedBallOf_subset_of_add_radius_le P.metric hr ha.le hra hx
        (show riemannianEDistOf P.metric x y ≤ ENNReal.ofReal a from le_of_lt hy)
    have hgerm : ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace I z,
        g'.inner z v w = P.metric.inner z v w := by
      filter_upwards [hU.mem_nhds (hRU hyR)] with z hz
      intro v w
      exact congrArg (fun A => A v w) (hsame z hz)
    have hbound : CurvatureOperator.Derivatives.curvDerivNorm 0 g' y ≤ C := by
      rw [CurvatureOperator.Derivatives.curvDerivNorm_eq_of_metric_eventuallyEq g' P.metric y hgerm 0]
      exact hcurv y hyR
    have hsq : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g' y 4 (metricRm04At g' y) ≤ C ^ 2 := by
      change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g' y 4 (metricRm04At g' y)) ≤ C at hbound
      have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans hbound
      have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hC).2 hbound
      rwa [Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg _ _ _ _)] at h
    exact (mul_le_mul_of_nonneg_left hsq (pow_nonneg ha.le 4)).trans hac
  exact Bounds.hasInjRadiusAt_of_expMap_injOn { P with metric := g' } x (mul_pos hiota ha)
    (hinj P.M g' hcomplete x a ha hcontrol hvol')

end DifferentialGeometry.Geometry
