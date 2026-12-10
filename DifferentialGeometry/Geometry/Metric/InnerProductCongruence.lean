module

public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Manifold.Background

namespace DifferentialGeometry

theorem inner_eq_of_eq_point_and_coe_eq {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold ThreeModel ∞ N] (g : SmoothRiemannianMetric ThreeModel N) {p q : N} (h : p = q)
    (a b : TangentSpace ThreeModel p) (a' b' : TangentSpace ThreeModel q)
    (ha : (a : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = a') (hb : (b : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = b') :
    g.inner p a b = g.inner q a' b' := by
  subst h
  rw [show a = a' from ha, show b = b' from hb]

end DifferentialGeometry
