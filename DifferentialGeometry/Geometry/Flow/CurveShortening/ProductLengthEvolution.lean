module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.IntegralBounds
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeTrace
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Basic
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Geometry.Metric.SolutionBasic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Analysis.Calculus.MatrixRiccati
public import DifferentialGeometry.Analysis.Matrix.ScalarInverse
public import DifferentialGeometry.Analysis.Normed.FiniteSum
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.Product
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeComponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Heat.NormSquared
public import DifferentialGeometry.Analysis.ODE.MatrixGram
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.UhlenbeckReaction
public import DifferentialGeometry.Geometry.Curvature.Bounds.Reaction
public import DifferentialGeometry.Geometry.Curvature.Bounds.ComponentNorm
public import DifferentialGeometry.Analysis.Parabolic.Reaction
public import DifferentialGeometry.Analysis.FiniteSum.ProdDelta
public import DifferentialGeometry.Analysis.Parabolic.Bernstein.TowerHeatBound
public import DifferentialGeometry.Geometry.Curvature.Components.Christoffel
public import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import DifferentialGeometry.Geometry.Curvature.Contractions.CurvatureAction
public import DifferentialGeometry.Geometry.Operator.Gradient.CotangentSharpSmoothness
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.ComponentBounds
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartMetricJets
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoordRiemann
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.CurvatureRegularity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.FamilyRegularity
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelCurvature
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
public import DifferentialGeometry.Geometry.Bundle.Frame
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.Koszul
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelDifference
public import DifferentialGeometry.Geometry.Connection.Coordinates.ChristoffelVariation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import DifferentialGeometry.Analysis.Matrix.Inverse
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductGeometry
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RicciTimeContinuity
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramMetricFamilySmoothOn
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import Mathlib.Tactic.Linter.Style
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Analysis.Matrix.SmoothInverse
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.FirstOrder.DirichletPairing
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.Scalar
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Smoothness
public import DifferentialGeometry.Geometry.Metric.Family.Descent
public import DifferentialGeometry.Geometry.Metric.Quotient
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Metric.Family.Product
public import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Family.Stationary
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Product
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductSolution
public import DifferentialGeometry.Geometry.Flow.CurveShortening.WindowGluing

public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    {D : RealTimeInterval} {a b s u : ℝ}

omit [SigmaCompactSpace M] in
theorem map_energy_eq (c : ProductCurve M) (A : QuotientProductAtlas I M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.energy (fun τ => quotientProductMetric A (g τ) lambda hlambda) t =
      c.energy g lambda t := by
  let _ := A.charts
  let _ := A.smoothManifold
  simp only [CurveMap.energy, CurveMap.integral, ProductCurve.energy, ProductCurve.integral]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [c.map_curvatureSq_eq A g lambda hlambda hc hi x t ht,
    c.map_speed_eq A g lambda hlambda hc x t ht]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.ProductCurve
