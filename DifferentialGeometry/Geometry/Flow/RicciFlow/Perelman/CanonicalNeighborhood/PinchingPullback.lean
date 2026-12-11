module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum

public section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature

variable {E F H JH M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace JH]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F JH}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace JH N] [IsManifold J ∞ N] [T2Space N]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem PhiAlmostNonnegative.localPullback
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)} {W : Set ℝ} {Phi : ℝ → ℝ}
    (hS : PhiAlmostNonnegative S W Phi)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) :
    PhiAlmostNonnegative (S.localPullback f hf) W Phi := by
  intro t ht x
  change curvatureOperatorLowerBoundAt
    (localPullMetric (S.metric t) f hf) x
    (metricAlgebraicCurvatureTensorAt (localPullMetric (S.metric t) f hf) x)
    (Phi (metricScalarAt (localPullMetric (S.metric t) f hf) x))
  rw [metricScalarAt_localPull, curvatureOperatorLowerBoundAt_localPullMetric_iff]
  exact hS t ht (f x)

end DifferentialGeometry.RicciFlow.Perelman
