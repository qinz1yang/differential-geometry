module

public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import Mathlib.Geometry.Manifold.Instances.Real

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X]

theorem ricTower_normSq_le (g : SmoothRiemannianMetric (𝓡 3) X) (s : ℕ) (y : X) :
    normSq0S g y (2 + s) (Bounds.ricCovTower g g s y) ≤ 3 ^ (s + 4) * curvDerivNormSq s g y := by
  have h := Bounds.sqrt_normSq0S_ricCovTower_le_curvDerivNorm (I := 𝓡 3) (M := X) g s y
  have e : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  rw [e, show 2 + s + 2 = s + 4 by omega] at h
  unfold curvDerivNorm at h
  rw [← Real.sqrt_mul (by positivity)] at h
  have hc : 0 ≤ curvDerivNormSq s g y := normSq0S_nonneg _ _ _ _
  exact (Real.sqrt_le_sqrt_iff (by positivity)).1 h

end DifferentialGeometry.Geometry.Curvature
