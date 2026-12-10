module

public import DifferentialGeometry.Geometry.Curvature.OpenEmbeddingPullback
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

theorem scalar_eq_of_scaled_inner_local {M N : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold ThreeModel ∞ N] [T2Space N]
    (gW : SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (J : M → N) (hJ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ J)
    (hinj : Function.Injective J) {q : ℝ} (hq : 0 < q)
    (hinner : ∀ x (v z : TangentSpace ThreeModel x), gW.inner x v z =
      q * h.inner (J x) (mfderiv ThreeModel ThreeModel J x v) (mfderiv ThreeModel ThreeModel J x z))
    (x : M) : metricScalarAt gW x = metricScalarAt h (J x) / q := by
  have heq : gW = pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric q hq h) J hJ hinj := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v z
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner]
    exact hinner y v z
  rw [heq]
  exact metricScalarAt_pullbackMetricOfInjectiveLocalDiffeomorph_scale h J hJ hinj q hq x

end DifferentialGeometry.Geometry.Curvature
