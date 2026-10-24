import Mathlib.Analysis.Calculus.MeanValue
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
import DifferentialGeometry.Geometry.Neck.CurvatureExpression
import DifferentialGeometry.Geometry.Neck.ExpressionBounds
import DifferentialGeometry.Geometry.Neck.RicciActionExpression
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.TimeExpression

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow

def ordinaryRicciTimeExpression : CurvatureExpression 2 :=
  .add CurvatureExpression.ricci.timeDerivative
    (.smul (-1) CurvatureExpression.ricci.ricciAction)

def ricciOrdinaryTimeBound (d : ℕ) (C : ℝ) : ℝ :=
  ordinaryRicciTimeExpression.normBound d C

theorem ricciOrdinaryTimeBound_nonneg (d : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    0 ≤ ricciOrdinaryTimeBound d C :=
  ordinaryRicciTimeExpression.normBound_nonneg d C hC

section Generic

end Generic

end DifferentialGeometry.RicciFlow
end

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.RicciFlow

end DifferentialGeometry.RicciFlow
