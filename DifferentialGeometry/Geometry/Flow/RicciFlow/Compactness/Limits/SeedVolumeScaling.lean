module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Measure.BallComparison
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology

theorem seed_volume_scaleMetric {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) {lam : ℝ} (hlam : 0 < lam) (p : M) {r₀ w : ℝ}
    (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ENNReal.ofReal (w * (r₀ / Real.sqrt lam) ^ 3) ≤
      Integral.Measure.riemannianVolumeMeasure ThreeModel M g
        (riemannianBallOf g p (r₀ / Real.sqrt lam))) :
    ENNReal.ofReal (w * r₀ ^ 3) ≤
      Integral.Measure.riemannianVolumeMeasure ThreeModel M (scaleMetric lam hlam g)
        (riemannianBallOf (scaleMetric lam hlam g) p r₀) := by
  have hfr : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have key := (Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff g lam hlam p
    (r₀ / Real.sqrt lam) (ENNReal.ofReal w)).mpr (by
      rw [hfr, ← ENNReal.ofReal_pow (div_nonneg hr₀.le (Real.sqrt_nonneg _)),
        ← ENNReal.ofReal_mul hw.le]
      exact hseed)
  rw [mul_div_cancel₀ r₀ hs, hfr, ← ENNReal.ofReal_pow hr₀.le, ← ENNReal.ofReal_mul hw.le] at key
  exact key

end FILL910
