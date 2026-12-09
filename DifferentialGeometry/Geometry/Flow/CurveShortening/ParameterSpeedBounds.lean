module

public import DifferentialGeometry.Analysis.ODE.ScalarParameterDerivatives
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ArcLengthBounds
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ArcLengthTensorBounds
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ParameterDerivatives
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

public section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

variable [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

open scoped Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b T : ℝ}

namespace CurveMap

omit [SigmaCompactSpace M] in
theorem contDiff_q_slice (G : SolutionFamily (I := I) (M := M)) (c : CurveMap M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) : ContDiff ℝ ∞ (fun x => c.q G x t) := by
  have hT := c.unitTangent_contMDiff G.metric J hc hi t ht
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((c.curvatureSq_contDiff G.metric J hc hi t ht).contDiffAt).add
    (contDiffWithinAt_univ.mp (c.contDiffWithinAt_ricciTangent_slice (G.metric t) J hc
      (c.unitTangent G.metric) (c.unitTangent G.metric) x t ht hT hT))

end CurveMap
end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap
