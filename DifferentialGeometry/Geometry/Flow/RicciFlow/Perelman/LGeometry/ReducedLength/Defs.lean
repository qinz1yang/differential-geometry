module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open scoped ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

def redLength
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x y : M)
    (tau : Real) : Real :=
  lCost S T x y tau / (2 * Real.sqrt tau)

end DifferentialGeometry.RicciFlow.Perelman
