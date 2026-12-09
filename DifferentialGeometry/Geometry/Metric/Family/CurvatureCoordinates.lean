module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Curvature.Components.Christoffel

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

namespace SolutionFamily
omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionCurvatureCoordAt
    (S : SolutionFamily (I := I) (M := M))
    (x₀ : M) (s : Real) :
    DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
      (S.connection s) x₀ := by
  have htop :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (I := I) (E := E) (M := M) (S.connection s) ∞ := by
    simpa [SolutionFamily.connection, SolutionFamily.family_connection, DifferentialGeometry.Geometry.Curvature.metricCov] using
      DifferentialGeometry.Geometry.Curvature.metricCov_smooth (I := I) (M := M) (S.metric s)
  exact DifferentialGeometry.Geometry.Curvature.connection_curvature_coord_of_christoffel
    (I := I) (S.connection s) htop x₀

end SolutionFamily
end DifferentialGeometry.RicciFlow
