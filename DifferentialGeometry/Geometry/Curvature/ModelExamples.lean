module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Neck.Scalar
public import DifferentialGeometry.Geometry.Neck.StandardCapMetric

public section

noncomputable section

open scoped Topology

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_metricScalarAt_ne_zero :
    ∃ g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, ∃ x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, metricScalarAt g x ≠ 0 :=
  ⟨DifferentialGeometry.Geometry.Neck.metric, 0, by
    rw [DifferentialGeometry.Geometry.Neck.metricScalarAt_zero]
    norm_num⟩

theorem exists_curvatureOperatorNonnegative_and_metricScalarAt_ne_zero :
    ∃ g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      (∀ x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) g x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) ∧
      ∃ x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, metricScalarAt g x ≠ 0 :=
  ⟨DifferentialGeometry.Geometry.Neck.metric,
    fun x => DifferentialGeometry.Geometry.Curvature.metric_curvatureOperator_nonnegative x,
    0, by
      rw [DifferentialGeometry.Geometry.Neck.metricScalarAt_zero]
      norm_num⟩

end DifferentialGeometry.Geometry.Curvature
