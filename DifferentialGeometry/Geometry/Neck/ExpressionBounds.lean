module

public import DifferentialGeometry.Geometry.Neck.RicciActionExpression
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Pi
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
public import DifferentialGeometry.Geometry.Metric.Path.Composition

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow

def CurvatureExpression.maxOrder : {s : ℕ} → CurvatureExpression s → ℕ
  | _, .curvature k => k
  | _, .zero _ => 0
  | _, .add A B => max A.maxOrder B.maxOrder
  | _, .smul _ A => A.maxOrder
  | _, .product A B => max A.maxOrder B.maxOrder
  | _, .perm _ A => A.maxOrder
  | _, .trace A => A.maxOrder

def CurvatureExpression.normBound (d : ℕ) (C : ℝ) : {s : ℕ} → CurvatureExpression s → ℝ
  | _, .curvature _ => C
  | _, .zero _ => 0
  | _, .add A B => A.normBound d C + B.normBound d C
  | _, .smul c A => |c| * A.normBound d C
  | _, .product A B => A.normBound d C * B.normBound d C
  | _, .perm _ A => A.normBound d C
  | s, .trace A => Real.sqrt ((d : ℝ) ^ (s + 2)) * A.normBound d C

theorem CurvatureExpression.normBound_nonneg (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {s : ℕ} (A : CurvatureExpression s) : 0 ≤ A.normBound d C := by
  induction A with
  | curvature k => exact hC
  | zero s => exact le_rfl
  | add A B ihA ihB => exact add_nonneg ihA ihB
  | smul c A ih => exact mul_nonneg (abs_nonneg c) ih
  | product A B ihA ihB => exact mul_nonneg ihA ihB
  | perm e A ih => exact ih
  | trace A ih => exact mul_nonneg (Real.sqrt_nonneg _) ih

theorem CurvatureExpression.maxOrder_spatialDerivative_le {s : ℕ} (A : CurvatureExpression s) :
    A.spatialDerivative.maxOrder ≤ A.maxOrder + 1 := by
  induction A with
  | curvature k => exact le_rfl
  | zero s => exact Nat.zero_le _
  | add A B ihA ihB => simp only [spatialDerivative, maxOrder]; omega
  | smul c A ih => exact ih
  | product A B ihA ihB => simp only [spatialDerivative, maxOrder]; omega
  | perm e A ih => exact ih
  | trace A ih => exact ih

theorem order_sumFin_le {s : ℕ} (n : ℕ) (A : Fin n → CurvatureExpression s)
    (N : ℕ) (hA : ∀ q, (A q).maxOrder ≤ N) : (CurvatureExpression.sumFin n A).maxOrder ≤ N := by
  induction n with
  | zero => exact Nat.zero_le N
  | succ n ih => exact max_le (hA 0) (ih (fun q => A q.succ) (fun q => hA q.succ))

theorem order_action_le {s : ℕ} (A : CurvatureExpression s) :
    A.ricciAction.maxOrder ≤ A.maxOrder := by
  apply order_sumFin_le
  intro q
  change max 0 A.maxOrder ≤ A.maxOrder
  omega

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompleteSpace E] [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

end DifferentialGeometry.RicciFlow
