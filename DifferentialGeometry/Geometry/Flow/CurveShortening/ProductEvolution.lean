module

public import DifferentialGeometry.Analysis.Calculus.TimeJet.SpatialDerivatives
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
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Ramps

@[expose] public section

section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}

omit [SigmaCompactSpace M] in
theorem map_ricciTangent_eq (c : ProductCurve M) (A : QuotientProductAtlas I M)
    (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.ricciTangent (quotientProductFamily A G lambda hlambda) x t =
      c.ricciTangent G lambda x t := by
  let _ := A.charts
  let _ := A.smoothManifold
  have hricci := quotientProduct_iterCov_ricci_apply A (G.metric t) lambda hlambda 0
    (c.coverLift x t) (fun _ => c.unitTangent G.metric lambda x t)
  dsimp only [CurveMap.ricciTangent, ProductCurve.ricciTangent, quotientProductFamily,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
  rw [c.map_unitTangent_eq A G.metric lambda hlambda hc x t ht]
  have hricci' :
      (metricRicciAt (quotientProductMetric A (G.metric t) lambda hlambda)
        (productCoverProjection (M := M) (c.coverLift x t)))
          (fun _ => mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
            (productCoverProjection (M := M)) (c.coverLift x t)
            (c.unitTangent G.metric lambda x t)) =
      (metricRicciAt (G.metric t) (c.projection.lift x t))
        (fun _ => (c.unitTangent G.metric lambda x t).1) := by
    simpa only [iterCov, Nat.rec_zero, Nat.add_zero, metricRicci_apply,
      ProductCurve.coverLift] using! hricci
  have he (v : E × ℝ) :
      (metricRicciAt (quotientProductMetric A (G.metric t) lambda hlambda)
        (productCoverProjection (M := M) (c.coverLift x t))) (fun _ => v) =
      (metricRicciAt (quotientProductMetric A (G.metric t) lambda hlambda)
        (c.map.lift x t)) (fun _ => v) :=
    congrArg (fun q => (metricRicciAt
      (quotientProductMetric A (G.metric t) lambda hlambda) q) (fun _ => v))
      (c.coverProjection_lift x t)
  convert (he _).symm.trans hricci' using 1 <;>
    congr 1 <;> funext i <;> fin_cases i <;> rfl

end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

end
end

section

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}

end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

end
end

section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def regularizedCurvature (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda ε x t : ℝ) : ℝ :=
  Real.sqrt (c.curvatureSq g lambda x t + ε ^ 2)

variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b s u : ℝ}

end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

end
end
