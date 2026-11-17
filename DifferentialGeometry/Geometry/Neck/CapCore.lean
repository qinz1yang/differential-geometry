module

public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import DifferentialGeometry.Topology.Homotopy.LoopModel

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]

theorem _root_.DifferentialGeometry.Geometry.Neck.capCore_image_closedBall (F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.ThreeSpaceModel DifferentialGeometry.Topology.Manifold.ThreeSpaceModel DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M ∞)
    (h : _root_.Metric.closedBall (0 : DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) 1 ⊆ F.source) :
    Nonempty (CapCore (F '' _root_.Metric.closedBall (0 : DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) 1)) :=
  ⟨CapCore.ball F h rfl⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.CapCore.ne_univ {K : Set M} (cap : CapCore K) : K ≠ univ := by
  intro hK
  have h := (DifferentialGeometry.Geometry.Neck.CapCore.frontier_nonempty cap)
  rw [hK, frontier_univ] at h
  exact not_nonempty_empty h
end DifferentialGeometry.Geometry.Neck
