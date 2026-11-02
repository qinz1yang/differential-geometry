import Mathlib.Analysis.InnerProductSpace.PiL2
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.ChartComponentFrameTrace
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalSecondDerivativeFormula
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.Coordinates
import DifferentialGeometry.Analysis.Elliptic.Operator.ChartLocalLaplacian
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SmoothExtensionExpansion
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.LocalSecondCovariantDerivativeProjection
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SmoothExtensionComponent
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.Completeness
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.CompletenessLp
import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.Defs
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.JinvContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.NormComparison
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Metric.InverseGramLowerBound
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.CurvatureCommutation
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.TensorRS
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Weitzenbock
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity
import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.Components.RicciTrace
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
import DifferentialGeometry.Geometry.Curvature.DiskSectionalDensity
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConformalEnergy
import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskMetricVariation
import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Identities
import DifferentialGeometry.Geometry.Curvature.Components.Lowering
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Defs
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential
import DifferentialGeometry.Geometry.Curvature.Riemann.ThreeDimensionalRicci

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M]

variable {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {t : ℝ} {U : ℂ → M} {z : ℂ}

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem diskMapMetricVariationDensity_eq_neg_ricciTrace_of_hasDerivAt
    {Ric : M → E → E → ℝ}
    (h : ∀ X Y : E, HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
      (-2 * Ric (U z) X Y) t) :
    diskMapMetricVariationDensity G t U z =
      -(Ric (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) +
        Ric (U z) (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) := by
  have h1 := (h (diskMapPartial U z 1) (diskMapPartial U z 1)).deriv
  have h2 := (h (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)).deriv
  rw [diskMapMetricVariationDensity, h1, h2]
  ring

namespace Curvature

theorem real_eq_zero_of_eq_neg_self (a : ℝ) (h : a = -a) : a = 0 := by
  linarith only [h]

theorem ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormalBasis
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j : Fin 3, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) :
    ricciTensor (I := 𝓘(ℝ, E)) g x (basis 0) (basis 0) +
        ricciTensor (I := 𝓘(ℝ, E)) g x (basis 1) (basis 1) =
      sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis 0) (basis 1) +
        metricScalarAt (I := 𝓘(ℝ, E)) g x / 2 := by
  have hdim : Module.finrank ℝ E = 3 := by
    have h : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 3 := by
      simpa using Module.finrank_eq_card_basis basis
    exact h
  exact ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormal
    g x hdim (basis 0) (basis 1) (by simpa using hON 0 0) (by simpa using hON 1 1)
    (by simpa [show (0 : Fin 3) ≠ 1 by decide] using hON 0 1)

end Curvature

end DifferentialGeometry.Geometry
