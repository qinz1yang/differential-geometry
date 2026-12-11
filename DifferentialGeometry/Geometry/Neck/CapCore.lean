module

public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import DifferentialGeometry.Topology.Homotopy.LoopModel

public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]

theorem _root_.DifferentialGeometry.Geometry.Neck.capCore_image_closedBall (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M ∞)
    (h : _root_.Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ⊆ F.source) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore (F '' _root_.Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1)) :=
  ⟨DifferentialGeometry.Topology.ThreeManifold.CapCore.ball F h rfl⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.CapCore.ne_univ {K : Set M} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore K) : K ≠ univ := by
  intro hK
  have h := (DifferentialGeometry.Topology.ThreeManifold.CapCore.frontier_nonempty cap)
  rw [hK, frontier_univ] at h
  exact not_nonempty_empty h
end DifferentialGeometry.Geometry.Neck
