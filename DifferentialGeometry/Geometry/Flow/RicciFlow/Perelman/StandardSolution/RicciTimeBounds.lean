module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Geometry.Neck.ExpressionBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.TimeExpression

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow

def ordinaryRicciTimeExpression : DifferentialGeometry.Geometry.Neck.CurvatureExpression 2 :=
  .add DifferentialGeometry.Geometry.Neck.CurvatureExpression.ricci.timeDerivative
    (.smul (-1) DifferentialGeometry.Geometry.Neck.CurvatureExpression.ricci.ricciAction)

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
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.RicciFlow

end DifferentialGeometry.RicciFlow
