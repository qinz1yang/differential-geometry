module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open scoped _root_.Manifold ContDiff

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

def IsLAdaptedAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (s : Real) : Prop :=
  covDerivAlong (I := I) (S.metric (T - s ^ 2)) alpha P s =
    (-2 * s) •
      ricciSharp (I := I) (S.metric (T - s ^ 2)) (alpha s) (P s)

def IsLAdapted
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (J : Set Real) : Prop :=
  ∀ s ∈ J, IsLAdaptedAt S T alpha P s

end DifferentialGeometry.RicciFlow.Perelman
