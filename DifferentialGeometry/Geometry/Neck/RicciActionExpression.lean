module

public import DifferentialGeometry.Geometry.Neck.ResidualExpression
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor.RSTensor Bundle.continuousMultilinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature

def ricciSlotPermutation (s : ℕ) (q : Fin s) : Fin (2 + s) ≃ Fin (s + 2) :=
  (finCongr (Nat.add_comm 2 s)).trans (Equiv.swap 0 q.succ.succ)

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature

def CurvatureExpression.ricci : CurvatureExpression 2 :=
  .trace (.perm covariantFourTracePerm (.curvature 0))

def CurvatureExpression.ricciAction {s : ℕ} (A : CurvatureExpression s) : CurvatureExpression s :=
  sumFin s (fun q => .trace (.perm (ricciSlotPermutation s q) (.product ricci A)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompleteSpace E]

variable [BoundarylessManifold I M]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

end DifferentialGeometry.RicciFlow
