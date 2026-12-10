module

public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic

public section

noncomputable section

open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Geodesic.Chart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem chartChristoffelContraction_opens_basepoint_eq
    (U : TopologicalSpace.Opens F) (G : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (α β : U) (v w y : F) :
    Equation.chartChristoffelContraction G α v w y =
      Equation.chartChristoffelContraction G β v w y := by
  rfl

end DifferentialGeometry.Geometry.Geodesic.Chart
