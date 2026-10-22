import Mathlib
import DifferentialGeometry.Analysis.Calculus.Compactness.DiagonalSubsequence
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantDerivativeQuadraticBounds
import DifferentialGeometry.Geometry.Comparison.Variation.Field.ChartConstruction
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
import DifferentialGeometry.Geometry.Connection.ParsevalFrameField
import DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.TensorRS
import DifferentialGeometry.Geometry.Coordinates.RadialPairing
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Weitzenbock
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.ParsevalTrace
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FixedRegionMargin
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.Metric
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.Polar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCap
import DifferentialGeometry.Geometry.Metric.CompactSourceCurves
import DifferentialGeometry.Geometry.Metric.Conformal.Connection
import DifferentialGeometry.Geometry.Metric.Conformal.Operators
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.LaplacianDifference
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError
import DifferentialGeometry.Geometry.Metric.CurveVariation
import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
import DifferentialGeometry.Geometry.Neck.Naturality
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.ProductOrientation
import DifferentialGeometry.Topology.Manifold.ScaledClosedBall

noncomputable section
open MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.StandardCap

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Cap := {x : E3 // ‖x‖ ≤ transitionEnd}
private instance : CompactSpace Cap :=
  (DifferentialGeometry.Topology.Manifold.closedBallUnitHomeomorph transitionEnd_pos).symm.compactSpace
private instance : MeasurableSpace E3 := borel E3
private instance : BorelSpace E3 := ⟨rfl⟩

private theorem cap_volume_ne_top :
    riemannianVolumeMeasure (𝓡 3) E3 metric {x | ‖x‖ ≤ transitionEnd} ≠ (∞ : ℝ≥0∞) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 3) E3 metric) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts metric
  exact (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace Cap)).measure_lt_top.ne

theorem cap_volume_margin_of_precision_le (δ Q : ℝ) (hδ : 0 < δ) (hQ : 0 < Q)
    (hsmall : δ ≤ Real.pi /
      (8 * (riemannianVolumeMeasure (𝓡 3) E3 metric {x | ‖x‖ ≤ transitionEnd}).toReal + 1)) :
    ENNReal.ofReal (8 * Q ^ (-3 / 2 : ℝ)) *
        riemannianVolumeMeasure (𝓡 3) E3 metric {x | ‖x‖ ≤ transitionEnd} +
      ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) ≤
      ENNReal.ofReal (2 * Real.pi / δ) * ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) := by
  let V := riemannianVolumeMeasure (𝓡 3) E3 metric {x | ‖x‖ ≤ transitionEnd}
  have hV : ENNReal.ofReal V.toReal = V := ENNReal.ofReal_toReal cap_volume_ne_top
  have hp : 0 < 8 * V.toReal + 1 := by positivity
  have hbound : 8 * V.toReal + 1 ≤ 2 * Real.pi / δ := by
    have hs := (le_div_iff₀ hp).mp hsmall
    exact (le_div_iff₀ hδ).mpr (by nlinarith [Real.pi_pos])
  have hqn : 0 ≤ Q ^ (-3 / 2 : ℝ) := Real.rpow_nonneg hQ.le _
  change ENNReal.ofReal (8 * Q ^ (-3 / 2 : ℝ)) * V + ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) ≤ _
  rw [← hV, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) hqn, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    8 * Q ^ (-3 / 2 : ℝ) * V.toReal + Q ^ (-3 / 2 : ℝ) =
      (8 * V.toReal + 1) * Q ^ (-3 / 2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound hqn

end DifferentialGeometry.RicciFlow.StandardCap
