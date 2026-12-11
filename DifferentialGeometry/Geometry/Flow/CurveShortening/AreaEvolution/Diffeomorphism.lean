module

public import DifferentialGeometry.Geometry.Metric.Family.SolutionFamilyPullback
public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic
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
public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea

public section

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]

omit [T2Space M] in
theorem loopFamilyLeastArea_postcomposeDiffeomorph
    (g : ℝ → SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (γ : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop M) (t : ℝ) :
    Basic.loopFamilyLeastArea (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) Φ.symm)
      (fun s => (⟨Φ, Φ.continuous⟩ : C(M, A)).comp (γ s)) t =
      Basic.loopFamilyLeastArea g γ t := by
  unfold Basic.loopFamilyLeastArea
  rw [DifferentialGeometry.Geometry.Measure.Area.competitorAreas_pullbackDiffeo]
  congr 2
  ext theta
  exact Φ.symm_apply_apply (γ t theta)

theorem scalarMinimum_pullback [I.Boundaryless]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (t : ℝ) :
    Basic.scalarMinimum (S.pullback Φ.symm) t = Basic.scalarMinimum S t := by
  unfold Basic.scalarMinimum
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨Φ.symm x, (S.pullback_scalar Φ.symm t x).symm⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨Φ x, ?_⟩
    change (S.pullback Φ.symm).scalar t (Φ x) = S.scalar t x
    rw [S.pullback_scalar, Φ.symm_apply_apply]

end DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution

end

end
