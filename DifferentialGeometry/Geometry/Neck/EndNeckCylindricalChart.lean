module

public import DifferentialGeometry.Geometry.Neck.RetainedNeckSide
public import DifferentialGeometry.Geometry.Neck.Chart

public import DifferentialGeometry.Geometry.Neck.NormalizedCylindricalChart

public section

noncomputable section

open Set Bundle Manifold Function
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem endNeckNormalizedNeck_cylindricalChart_target
    (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (y : Sphere 2) :
    ((endNeckNormalizedNeck r δ hδ hδ1 hr k y).cylindricalChart.target : Set ThreeSpace) =
      Set.range fun z : StaticCap.neckBuffer δ => DifferentialGeometry.Geometry.Neck.endNeckMap r δ z := by
  rw [StaticCap.NormalizedNeck.cylindricalChart_target, endNeckNormalizedNeck_chart]

theorem endNeckNormalizedNeck_cylindricalChart_metricCloseOn
    (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (y : Sphere 2) (hk : 2 ≤ k) :
    (endNeckNormalizedNeck r δ hδ hδ1 hr k y).cylindricalChart.metricCloseOn DifferentialGeometry.Geometry.Neck.metric δ
      (StaticCap.neckClosedTest δ) :=
  (endNeckNormalizedNeck r δ hδ hδ1 hr k y).cylindricalChart_metricCloseOn hk

theorem endNeckNormalizedNeck_cylindricalChart_metricCloseOn_zero
    (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (y : Sphere 2) :
    (endNeckNormalizedNeck r δ hδ hδ1 hr k y).cylindricalChart.metricCloseOn DifferentialGeometry.Geometry.Neck.metric 0
      (StaticCap.neckClosedTest δ) := by
  intro x hx j hj
  rw [StaticCap.NormalizedNeck.cylindricalChart_pullbackMetricCross]
  have hK : (endNeckNormalizedNeck r δ hδ hδ1 hr k y).normalizedMetric =
      (Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2)).restrictOpen
        (endNeckNormalizedNeck r δ hδ hδ1 hr k y).cylindricalChart.domain := by
    rw [endNeckNormalizedNeck_normalizedMetric, referenceMetric_eq_roundCylinderMetric_neckBuffer,
      roundCylinderMetric_eq_geometry]
    rfl
  rw [hK, metricDerivNorm_self]

end DifferentialGeometry.Geometry.Neck
