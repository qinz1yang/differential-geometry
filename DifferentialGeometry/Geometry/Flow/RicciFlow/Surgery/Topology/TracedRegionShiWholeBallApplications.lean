module

public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionShiWholeBall

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness

theorem curvatureDerivativeNorm_le_whole_ball_of_isTracedRegion (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) {τ s C₀ : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hC₀ : 0 < C₀)
    (htr : H.isTracedRegion t p (2 * s) (τ * s ^ 2) (C₀ / s ^ 2)) (m : ℕ) :
    ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p s,
      curvatureDerivativeNorm (H.stageMetric (H.activeStage t) t) m q ≤
        shiLocalUniformBound 3 m (C₀ * τ / 2)
            (Real.sqrt C₀ / (8 * Real.exp ((3 : ℝ) ^ 2 * (C₀ * τ / 2)))) *
          C₀ / Real.sqrt (τ / 2) ^ m / s ^ (m + 2) := by
  intro q hq
  rw [curvatureDerivativeNorm_eq_curvDerivNorm]
  exact ObservedHistory.shi_curvDerivNorm_le_on_ball_of_isTracedRegion H t p hτ hs hC₀ htr m q hq

theorem shi_whole_ball_of_isParabolicallyRmControlledBall (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) {s : ℝ} (hs : 0 < s)
    (hball : H.isParabolicallyRmControlledBall t p (2 * s)) (m : ℕ) :
    ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p s,
      curvDerivNorm m (H.stageMetric (H.activeStage t) t) q ≤
        shiLocalUniformBound 3 m (1 / 4 * 4 / 2)
            (Real.sqrt (1 / 4) / (8 * Real.exp ((3 : ℝ) ^ 2 * (1 / 4 * 4 / 2)))) *
          (1 / 4) / Real.sqrt (4 / 2) ^ m / s ^ (m + 2) := by
  have htr := (H.isParabolicallyRmControlledBall_iff_isTracedRegion t p (2 * s)).mp hball
  have e1 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
  have e2 : ((2 * s) ^ 2)⁻¹ = 1 / 4 / s ^ 2 := by
    field_simp
    ring
  rw [e2, e1] at htr
  exact ObservedHistory.shi_curvDerivNorm_le_on_ball_of_isTracedRegion H t p (by norm_num) hs (by norm_num) htr m

end FILL910
