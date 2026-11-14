module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

universe u

theorem finrank_threeSpace_eq_three : Module.finrank ℝ ThreeSpace = 3 := by simp

end DifferentialGeometry.Topology.Manifold

end

end

section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

universe u

theorem manifoldOrientation_cast_orientation
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] {n m : ℕ} (h : n = m)
    (O : DifferentialGeometry.ManifoldOrientation ThreeModel M n) (x : M) :
    (cast (congrArg (fun k => DifferentialGeometry.ManifoldOrientation ThreeModel M k) h)
      O).orientation x =
      Orientation.reindex ℝ (TangentSpace ThreeModel x) (finCongr h) (O.orientation x) := by
  subst m
  simp

end DifferentialGeometry.Topology.Manifold

end

section
noncomputable section
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.Manifold
universe u

end DifferentialGeometry.Topology.Manifold
end

end
