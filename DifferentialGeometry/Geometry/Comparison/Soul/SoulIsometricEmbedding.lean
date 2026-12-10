module

public import DifferentialGeometry.Geometry.Comparison.Soul.EmbeddedSliceEmbedding
public import DifferentialGeometry.Geometry.Comparison.Soul.InducedSliceMetric
public import DifferentialGeometry.Geometry.Submanifold.IsometricImmersion

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem embeddedSlice_inclusion_isRiemannianIsometricImmersion
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {S : Set M} (hconv : SoulConvexCore.IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let _ := embeddedSlice_isManifold hS
    DifferentialGeometry.Geometry.IsRiemannianIsometricImmersion
      (inducedSliceMetric g hS) g (Subtype.val : S → M) := by
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  apply DifferentialGeometry.Geometry.IsRiemannianIsometricImmersion.of_is_smooth_embedding
    (embeddedSlice_inclusion_isSmoothEmbedding g hEnorm hconv hB)
  intro p u v
  exact (inducedSliceMetric_inner g hS p u v).symm

end DifferentialGeometry.Geometry.Comparison.Soul

end
