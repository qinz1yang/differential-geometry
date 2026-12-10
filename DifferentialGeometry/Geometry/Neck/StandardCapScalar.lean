module

public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.OpenEmbeddingPullback
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false
noncomputable section

open Set Function Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Topology.Manifold.Background

theorem metricScalarAt_eq_div_of_scaled_inner
    {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold ThreeModel ∞ N] [T2Space N]
    {D : ℝ} (gW : SmoothRiemannianMetric ThreeModel (StaticCap.standardCapWindow D))
    (h : SmoothRiemannianMetric ThreeModel N)
    (J : StaticCap.standardCapWindow D → N) (hJ : IsSmoothEmbedding ThreeModel ThreeModel ∞ J)
    {q : ℝ} (hq : 0 < q)
    (hinner : ∀ x v z, gW.inner x v z =
      q * h.inner (J x) (mfderiv ThreeModel ThreeModel J x v)
        (mfderiv ThreeModel ThreeModel J x z))
    (x : StaticCap.standardCapWindow D) :
    metricScalarAt gW x = metricScalarAt h (J x) / q := by
  have hlocal : IsLocalDiffeomorph ThreeModel ThreeModel ∞ J := by
    obtain ⟨Q, hQng, hQns, hQimm⟩ := hJ.isImmersion
    apply isLocalDiffeomorph_of_injective_mfderiv J hJ.contMDiff _ rfl
    intro y
    exact injective_mfderiv_of_isImmersionAt ThreeModel ThreeModel J y
      ⟨Q, hQng, hQns, hQimm y⟩
  have heq : gW = pullbackMetricOfInjectiveLocalDiffeomorph
      (scaleMetric q hq h) J hlocal hJ.isEmbedding.injective := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v z
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner]
    exact hinner y v z
  rw [heq]
  exact metricScalarAt_pullbackMetricOfInjectiveLocalDiffeomorph_scale
    h J hlocal hJ.isEmbedding.injective q hq x

end DifferentialGeometry.Geometry.Neck

end
