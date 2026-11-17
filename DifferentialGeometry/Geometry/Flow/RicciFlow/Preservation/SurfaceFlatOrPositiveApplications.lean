module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.SurfaceFlatOrPositive
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Comparison.SurfaceFlatOrPositiveApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

theorem flat_or_exists_scalar_pos_of_sectional_nonneg_euclidean_two
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 2) M) (hg : SectionalBoundedBelow g 0) :
    (∀ x (v w z u : TangentSpace (𝓡 2) x),
        metricRm04StandardAt (I := 𝓡 2) (M := M) g x v w z u = 0) ∨
      ∃ h : SmoothRiemannianMetric (𝓡 2) M, ∀ x, 0 < metricScalarAt (I := 𝓡 2) h x :=
  flat_or_exists_scalar_pos_of_sectional_nonneg_dim_two finrank_euclideanSpace_fin g hg

theorem exists_scalar_pos_roundTwoSphere_of_flat_or_positive :
    ∃ h : SmoothRiemannianMetric (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∀ x, 0 < metricScalarAt (I := 𝓡 2) h x :=
  have :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (r := 1) (by norm_num))
  (flat_or_exists_scalar_pos_of_sectional_nonneg_euclidean_two roundTwoSphereShrinkerMetric
    roundTwoSphereShrinkerMetric_sectionalBoundedBelow_zero).resolve_left
    roundTwoSphereShrinkerMetric_not_flat

end DifferentialGeometry.RicciFlow
