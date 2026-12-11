module

public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleCompactness
public import DifferentialGeometry.Geometry.Metric.BundleInnerSelf

public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Comparison.Soul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem normalBundleFiber_inner_eq {g : SmoothRiemannianMetric I M}
    (hEnorm : IsMetricNorm (I := I) g) {S : Set M} (q : S) (v w : normalBundleFiber g S q) :
    inner ℝ v w = g.inner q.1 v.1 w.1 := by
  rw [Submodule.coe_inner]
  exact hEnorm.inner_eq q.1 v.1 w.1

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem normalBundleFiber_norm_eq {g : SmoothRiemannianMetric I M}
    (hEnorm : IsMetricNorm (I := I) g) {S : Set M} (q : S) (v : normalBundleFiber g S q) :
    ‖v‖ = Real.sqrt (g.inner q.1 v.1 v.1) := by
  rw [← normalBundleFiber_inner_eq hEnorm q v v, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]

variable [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem normalBundle_isContMDiffRiemannianBundle (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) {S : Set M} (hconv : SoulConvexCore.IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (maxSliceDim I S) → ℝ) ∞
      (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ) (normalBundleFiber g S) := by
  intro hS _ a _ _ _
  apply DifferentialGeometry.Geometry.Metric.isContMDiffRiemannianBundle_of_contMDiff_inner_self
  have hinc := normalBundleInclusion_contMDiff g hEnorm hconv hB
  refine ((tangentSquaredLength_contMDiff g).comp hinc).congr fun z => ?_
  exact normalBundleFiber_inner_eq hEnorm z.proj z.2 z.2

end DifferentialGeometry.Geometry.Comparison.Soul
