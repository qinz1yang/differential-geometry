module

public import DifferentialGeometry.Geometry.Metric.Defs
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology


universe u uE uH

section

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

noncomputable def lRegularizedSpeedSq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (s : Real) : Real :=
  (S.metric (T - s ^ 2)).inner (alpha s)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)

noncomputable def lRegularizedLagrangian
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (s : Real) : Real :=
  let g := S.metric (T - s ^ 2)
  let A := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s
  (1 / 2 : Real) * g.inner (alpha s) A A +
    2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s)

noncomputable def lRegularizedAction
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (a b : Real) : Real :=
  ∫ s in a..b, lRegularizedLagrangian S T alpha s

end

end DifferentialGeometry.RicciFlow.Perelman
