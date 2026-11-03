module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow

inductive CurvatureExpression : ℕ → Type where
  | curvature (k : ℕ) : CurvatureExpression (4 + k)
  | zero (s : ℕ) : CurvatureExpression s
  | add {s : ℕ} (A B : CurvatureExpression s) : CurvatureExpression s
  | smul {s : ℕ} (c : ℝ) (A : CurvatureExpression s) : CurvatureExpression s
  | product {s q : ℕ} (A : CurvatureExpression s) (B : CurvatureExpression q) :
      CurvatureExpression (s + q)
  | perm {s s' : ℕ} (e : Fin s ≃ Fin s') (A : CurvatureExpression s) : CurvatureExpression s'
  | trace {s : ℕ} (A : CurvatureExpression (s + 2)) : CurvatureExpression s

def CurvatureExpression.spatialDerivative : {s : ℕ} →
    CurvatureExpression s → CurvatureExpression (s + 1)
  | _, .curvature k => .curvature (k + 1)
  | _, .zero s => .zero (s + 1)
  | _, .add A B => .add A.spatialDerivative B.spatialDerivative
  | _, .smul c A => .smul c A.spatialDerivative
  | _, .product (s := s) (q := q) A B =>
      .add (.perm (leibnizLeftEquiv s q) (.product A.spatialDerivative B))
        (.perm (leibnizRightEquiv s q) (.product A B.spatialDerivative))
  | _, .perm e A => .perm (frontExtendEquiv e) A.spatialDerivative
  | s, .trace A => .trace (.perm (traceNablaShuffle s) A.spatialDerivative)

def baseTerm (e : Fin 8 ≃ Fin 8) : CurvatureExpression 4 :=
  .trace (.trace (.perm e (.product (.curvature 0) (.curvature 0))))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompleteSpace E]

end DifferentialGeometry.RicciFlow
