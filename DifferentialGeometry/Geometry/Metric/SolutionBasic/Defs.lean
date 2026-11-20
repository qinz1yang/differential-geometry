module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs

public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

abbrev RicciSectionFamily : Type _ :=
  Real -> DifferentialGeometry.Geometry.Curvature.Tensor02Section (I := I) (M := M)

abbrev RicciAtFamily : Type _ :=
  Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

structure SolutionFamily where
  metric : Real -> SmoothRiemannianMetric I M

namespace SolutionFamily

@[expose] noncomputable def connection
    (G : SolutionFamily (I := I) (M := M)) :
    Real -> CovariantDerivative I E (TangentSpace I : M -> Type _) :=
  fun t => DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I)
             (G.metric t)

@[expose] noncomputable def ricciAt
    (G : SolutionFamily (I := I) (M := M)) :
    RicciAtFamily (I := I) (M := M) :=
  fun t x => metricRicciAt (I := I) (M := M) (G.metric t) x

@[expose] noncomputable def scalar
    (G : SolutionFamily (I := I) (M := M)) :
    Real -> M -> Real :=
  fun t x => metricScalarAt (I := I) (M := M) (G.metric t) x

@[expose] noncomputable def rm04
    (G : SolutionFamily (I := I) (M := M)) :
    Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M) :=
  fun t => metricRm04 (I := I) (M := M) (G.metric t)

@[expose] noncomputable def ricci
    (G : SolutionFamily (I := I) (M := M)) :
    RicciSectionFamily (I := I) (M := M) :=
  fun t => metricRicci (I := I) (M := M) (G.metric t)

end SolutionFamily

end DifferentialGeometry.RicciFlow
