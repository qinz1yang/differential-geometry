module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Neck.Scalar
public import DifferentialGeometry.Geometry.Neck.StandardCapMetric

@[expose] public section

noncomputable section

open scoped Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Riemannian

theorem exists_metricScalarAt_ne_zero :
    ∃ g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.ThreeSpaceModel DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace, ∃ x : DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace, metricScalarAt g x ≠ 0 :=
  ⟨DifferentialGeometry.Geometry.Neck.StandardCap.metric, 0, by
    rw [DifferentialGeometry.Geometry.Neck.StandardCap.metricScalarAt_zero]
    norm_num⟩

theorem exists_curvatureOperatorNonnegative_and_metricScalarAt_ne_zero :
    ∃ g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.ThreeSpaceModel DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace,
      (∀ x : DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace, metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.Manifold.ThreeSpaceModel) (M := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) g x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.Manifold.ThreeSpaceModel) (M := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)) ∧
      ∃ x : DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace, metricScalarAt g x ≠ 0 :=
  ⟨DifferentialGeometry.Geometry.Neck.StandardCap.metric,
    fun x => DifferentialGeometry.Geometry.Neck.metric_curvatureOperator_nonnegative x,
    0, by
      rw [DifferentialGeometry.Geometry.Neck.StandardCap.metricScalarAt_zero]
      norm_num⟩

end DifferentialGeometry.Geometry.Riemannian
