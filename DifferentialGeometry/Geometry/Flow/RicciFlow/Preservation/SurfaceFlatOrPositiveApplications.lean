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

end DifferentialGeometry.RicciFlow
