import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Basic
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Topology.Manifold.ModelWithCorners

namespace DifferentialGeometry.Geometry.Curvature

open scoped _root_.Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem metricScalarAt_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) (x : M) :
    metricScalarAt (g.transContinuousLinearEquiv e) x = metricScalarAt g x := by
  change metricScalarAt (Diffeomorph.pullbackMetricCross g
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm) x = _
  rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric]
  exact metricScalarAt_localPull g
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm.isLocalDiffeomorph x

end

end DifferentialGeometry.Geometry.Curvature
