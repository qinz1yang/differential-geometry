module

public import DifferentialGeometry.Geometry.Curvature.PositiveSectional
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature

theorem exists_scalar_pos_roundTwoSphere_of_flat_or_positive :
    ∃ h : SmoothRiemannianMetric (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∀ x, 0 < metricScalarAt (I := 𝓡 2) h x :=
  ⟨roundTwoSphereShrinkerMetric, fun x => by
    rw [roundTwoSphereShrinkerMetric_scalarCurvature]
    norm_num⟩

end DifferentialGeometry.Geometry

end
