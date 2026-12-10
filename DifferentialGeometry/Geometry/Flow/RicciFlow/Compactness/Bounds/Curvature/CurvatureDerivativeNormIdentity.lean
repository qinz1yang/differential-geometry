module

public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Covariant
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Metric.Family.RicciTowerTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature


open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem curvNormSq_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (k : Nat) (t : Real) (x : M) :
    CurvatureOperator.Derivatives.curvDerivNormSq (I := I) (M := M) k (S.metric t) x =
      nablaKRm04NormSqIntrinsic (I := I) S k t x := by
  classical
  unfold CurvatureOperator.Derivatives.curvDerivNormSq nablaKRm04NormSqIntrinsic
  rw [CurvatureOperator.Derivatives.curvCovDeriv_normSq_eq (I := I) (M := M) (S.metric t) k x]
  exact congrArg
    (fun A => normSq0S (I := I) (S.metric t) x (4 + k) (A x))
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm_eq_iterCov (I := I) S t k).symm


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature
