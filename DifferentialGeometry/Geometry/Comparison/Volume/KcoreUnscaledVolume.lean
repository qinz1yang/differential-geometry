module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Scaling
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume

universe u

theorem unscaled_centre_volume {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g' : SmoothRiemannianMetric ThreeModel M) (w : M) (hQ : 0 < metricScalarAt g' w)
    {κ β : ℝ}
    (hvol : ∀ b : ℝ, 0 < b → b ≤ β →
      ENNReal.ofReal (κ * b ^ 3) ≤
        riemannianVolumeMeasure ThreeModel M (scaleMetric (metricScalarAt g' w) hQ g')
          (riemannianBallOf (scaleMetric (metricScalarAt g' w) hQ g') w b))
    (r : ℝ) (hr : 0 < r) (hrβ : r * Real.sqrt (metricScalarAt g' w) ≤ β) :
    ENNReal.ofReal (κ * r ^ 3) ≤ ballVolume g' w r := by
  set c := metricScalarAt g' w with hc
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hQ
  have h1 := hvol (Real.sqrt c * r) (mul_pos hsc hr) (by rw [mul_comm]; exact hrβ)
  have h2 : riemannianVolumeMeasure ThreeModel M (scaleMetric c hQ g')
      (riemannianBallOf (scaleMetric c hQ g') w (Real.sqrt c * r)) =
      ENNReal.ofReal (Real.sqrt c) ^ 3 * ballVolume g' w r := by
    have := volume_riemannianBallOf_scaleMetric (I := ThreeModel) c hQ g' w r
    rw [finrank_euclideanSpace_fin] at this
    exact this
  rw [h2] at h1
  have h3 : ENNReal.ofReal (κ * (Real.sqrt c * r) ^ 3) =
      ENNReal.ofReal (Real.sqrt c) ^ 3 * ENNReal.ofReal (κ * r ^ 3) := by
    rw [← ENNReal.ofReal_pow hsc.le, ← ENNReal.ofReal_mul (pow_nonneg hsc.le 3)]
    congr 1; ring
  rw [h3] at h1
  have hne : ENNReal.ofReal (Real.sqrt c) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (ne_of_gt (ENNReal.ofReal_pos.mpr hsc))
  have hnt : ENNReal.ofReal (Real.sqrt c) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_mul_iff_right hne hnt).mp h1

end DifferentialGeometry.Geometry.Comparison.Volume
