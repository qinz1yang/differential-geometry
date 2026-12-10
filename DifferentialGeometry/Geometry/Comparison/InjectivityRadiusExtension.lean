module

public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.MetricLocality
public import DifferentialGeometry.Geometry.Measure.BallMetricLocality
public import DifferentialGeometry.Geometry.Metric.Distance.LocalCompletion

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Comparison



open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
  [NeZero (Module.finrank Real E)]

theorem exists_complete_metric_extension_with_injectivity
    {kappa : Real} (hkappa : 0 < kappa) :
    ∃ eta : Real, 0 < eta ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
        [T2Space (TangentBundle I M)],
        ∀ (g : SmoothRiemannianMetric I M) (x : M) {a rho R : Real},
          0 < a → 0 < rho → a + rho ≤ R →
          IsCompact (riemannianClosedBallOf g x R) →
          (∀ y ∈ riemannianClosedBallOf g x R,
            rho ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g y 4 (metricRm04At g y) ≤ 1) →
          (∀ y ∈ riemannianClosedBallOf g x a,
            ENNReal.ofReal (kappa * rho ^ Module.finrank Real E) ≤
              riemannianVolumeMeasure I M g (riemannianBallOf g y rho)) →
          ∃ (g' : SmoothRiemannianMetric I M) (U : Set M),
            RiemannianMetricComplete g' ∧ IsOpen U ∧
            riemannianClosedBallOf g x R ⊆ U ∧
            (∀ z ∈ U, g'.inner z = g.inner z) ∧
            (∀ z (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v) ∧
            (∀ m : Nat, ∀ z ∈ U, curvDerivNorm m g' z = curvDerivNorm m g z) ∧
            (∀ r : Real, 0 ≤ r → r < R →
              riemannianClosedBallOf g' x r = riemannianClosedBallOf g x r) ∧
            ∀ y ∈ riemannianClosedBallOf g' x a,
              Set.InjOn (fun v : TangentSpace I y => expMap g' y v)
                {v | Real.sqrt (g'.inner y v v) < eta * rho} := by
  obtain ⟨iota, hiota, hinj⟩ :=
    CheegerGromovTaylor.InjectivityRadius.local_metric_injectivity
      (I := I) hkappa
  refine ⟨iota, hiota, ?_⟩
  intro M _ _ _ _ _ _ g x a rho R ha hrho hR hcompact hcurv hvol
  obtain ⟨g', U, hcomplete, hU, hballU, heq, hle, _, _, hclosed, _⟩ :=
    DifferentialGeometry.Geometry.exists_complete_metric_extension_of_riemannianClosedBall
      g x hcompact
  have hloc (z : M) (hz : z ∈ U) :
      ∀ᶠ y in 𝓝 z, ∀ v w : TangentSpace I y,
        g'.inner y v w = g.inner y v w := by
    filter_upwards [hU.mem_nhds hz] with y hy
    intro v w
    exact congrArg (fun A => A v w) (heq y hy)
  have hcurvEq : ∀ m : Nat, ∀ z ∈ U,
      curvDerivNorm m g' z = curvDerivNorm m g z := by
    intro m z hz
    exact DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvDerivNorm_eq_of_metric_eventuallyEq
      g' g z (hloc z hz) m
  refine ⟨g', U, hcomplete, hU, hballU, heq, hle, hcurvEq, hclosed, ?_⟩
  intro y hy
  have haR : a < R := by linarith
  rw [hclosed a ha.le haR] at hy
  have hballY :
      riemannianBallOf g' y rho = riemannianBallOf g y rho :=
    riemannianBallOf_eq_of_eqOn_outer_closedBall g g' ha.le hrho.le hR hy
      (fun z hz => heq z (hballU hz)) hle
  have hvol' :
      ENNReal.ofReal (kappa * rho ^ Module.finrank Real E) ≤
        riemannianVolumeMeasure I M g' (riemannianBallOf g' y rho) := by
    rw [DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_ball_eq_of_eqOn_outer_closedBall
      g g' ha.le hrho.le hR hy (fun z hz => heq z (hballU hz)) hle]
    exact hvol y hy
  have hcontrol :
      ∀ z ∈ riemannianBallOf g' y rho,
        rho ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g' z 4 (metricRm04At g' z) ≤ 1 := by
    intro z hz
    rw [hballY] at hz
    have hzR : z ∈ riemannianClosedBallOf g x R :=
      riemannianClosedBallOf_subset_of_add_radius_le g ha.le hrho.le hR hy
        (show riemannianEDistOf g y z ≤ ENNReal.ofReal rho from le_of_lt hz)
    have hzU : z ∈ U := hballU hzR
    have hnorm :=
      DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvDerivNormSq_eq_of_metric_eventuallyEq
        g' g z (hloc z hzU) 0
    have hsq :
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g' z 4 (metricRm04At g' z) =
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g z 4 (metricRm04At g z) := by
      change curvDerivNormSq 0 g' z = curvDerivNormSq 0 g z
      exact hnorm
    rw [hsq]
    exact hcurv z hzR
  exact hinj M g' hcomplete y rho hrho hcontrol hvol'



end DifferentialGeometry.Geometry.Comparison

end
