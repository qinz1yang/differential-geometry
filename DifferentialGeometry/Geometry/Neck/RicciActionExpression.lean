import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantFourTensor
import DifferentialGeometry.Geometry.Neck.CurvatureExpression
import DifferentialGeometry.Geometry.Neck.ResidualExpression
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.ODE.Basic
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.RingTheory.Derivation.Lie

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor.RSTensor Bundle.continuousMultilinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow

def ricciSlotPermutation (s : ℕ) (q : Fin s) : Fin (2 + s) ≃ Fin (s + 2) :=
  (finCongr (Nat.add_comm 2 s)).trans (Equiv.swap 0 q.succ.succ)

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
