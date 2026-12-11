module

public import DifferentialGeometry.Geometry.Comparison.Soul.NoncriticalDistance
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem mem_inwardMinimizingDirections_iff_expMap
    {g : DifferentialGeometry.SmoothRiemannianMetric I M}
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) {n q : M}
    {v : TangentSpace I q} :
    v ∈ DifferentialGeometry.Geometry.Comparison.Soul.inwardMinimizingDirections g hEnorm n q ↔
      g.inner q v v = 1 ∧ g.expMap (⟨q, dist n q • v⟩ : TangentBundle I M) = n := by
  rw [DifferentialGeometry.Geometry.Comparison.Soul.mem_inwardMinimizingDirections,
    expMap_smul_eq_intrinsicGeodesic g hEnorm q v (dist n q)]

theorem minimizingDirectionsTo_eq_setOf_expMap
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (S : Set M) (q : M) :
    DifferentialGeometry.Geometry.Comparison.Soul.minimizingDirectionsTo g hEnorm S q =
      {u | g.inner q u u = 1 ∧
        g.expMap (⟨q, Metric.infDist q S • u⟩ : TangentBundle I M) ∈ S} := by
  ext u
  change (g.inner q u u = 1 ∧ _ ∈ S) ↔ _
  rw [Set.mem_ofPred_eq (x := u), expMap_smul_eq_intrinsicGeodesic g hEnorm q u (Metric.infDist q S)]

end Bundle.ContMDiffRiemannianMetric
