import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.SlotPermutation
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.RingTheory.Derivation.Lie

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
