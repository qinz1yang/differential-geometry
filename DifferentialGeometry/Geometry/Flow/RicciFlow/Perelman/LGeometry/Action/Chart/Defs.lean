module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Basic

@[expose] public section

set_option autoImplicit false

section

namespace DifferentialGeometry.RicciFlow.Perelman

open MeasureTheory
open scoped ContDiff _root_.Manifold

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {D : RealTimeInterval}

noncomputable def lChartLagrangian
    (S : SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (r : Real) : Real :=
  inner Real
    (((1 / 2 : Real) • chartGramOp (I := I) (S.family D) p
      (T - (a + r) ^ 2, u.toFun r)) (u.deriv r))
    (u.deriv r) +
  2 * (a + r) ^ 2 * S.scalar (T - (a + r) ^ 2)
    ((extChartAt I p).symm (u.toFun r))

noncomputable def lChartAction
    (S : SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) : Real :=
  ∫ r in (0 : Real)..L, lChartLagrangian S D T a p u r

end DifferentialGeometry.RicciFlow.Perelman

end
