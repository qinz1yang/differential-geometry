module

public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SectionalScalarBound

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Metric
open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Sphere

theorem exists_smooth_curvature_nonneg_round_two_sphere :
    ∃ h : SmoothRiemannianMetric (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      SectionalBoundedBelow h 0 := by
  refine ⟨roundTwoSphereShrinkerMetric, ?_⟩
  exact (DimensionTwo.sectionalBoundedBelow_iff_two_mul_le_scalar_of_finrank_eq_two finrank_euclideanSpace_fin).2
    fun x => by rw [roundTwoSphereShrinkerMetric_scalarCurvature x]; norm_num

end DifferentialGeometry.Geometry.Metric.Sphere
