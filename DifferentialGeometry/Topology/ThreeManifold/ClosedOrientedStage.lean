module

public import DifferentialGeometry.Topology.Manifold.ClosedOriented
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology

def ThreeManifold.EventData.OrientedThreeStage.toClosedOrientedManifold (P : OrientedThreeStage.{u}) :
    DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3 where
  Carrier := P.Carrier
  orientation :=
    { dimension_eq := by simp
      orientation := P.orientation.orientation
      locally_constant := P.orientation.locally_constant }

@[simp] theorem ThreeManifold.EventData.OrientedThreeStage.toClosedOrientedManifold_carrier
    (P : OrientedThreeStage.{u}) :
    P.toClosedOrientedManifold.Carrier = P.Carrier := rfl

@[simp] theorem ThreeManifold.EventData.OrientedThreeStage.toClosedOrientedManifold_orientation_apply
    (P : OrientedThreeStage.{u}) (x : P.Carrier) :
    P.toClosedOrientedManifold.orientation.orientation x = P.orientation.orientation x := rfl

def Manifold.Background.TangentOrientationSection.ofManifoldOrientation {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (o : DifferentialGeometry.ManifoldOrientation ThreeModel M 3) :
    TangentOrientationSection M where
  orientation := o.orientation
  locally_constant := o.locally_constant

@[simp] theorem Manifold.Background.TangentOrientationSection.ofManifoldOrientation_apply {M : Type u}
    [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (o : DifferentialGeometry.ManifoldOrientation ThreeModel M 3) (x : M) :
    (TangentOrientationSection.ofManifoldOrientation o).orientation x = o.orientation x :=
  rfl

def ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold
    (M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3) :
    OrientedThreeStage.{u} where
  Carrier := M.Carrier
  orientation := DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofManifoldOrientation M.orientation

@[simp] theorem ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold_carrier
    (M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3) :
    (OrientedThreeStage.ofClosedOrientedManifold M).Carrier = M.Carrier := rfl

@[simp] theorem ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold_orientation_apply
    (M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3) (x : M.Carrier) :
    (OrientedThreeStage.ofClosedOrientedManifold M).orientation.orientation x =
      M.orientation.orientation x := rfl

theorem ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold
    (M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3) :
    (OrientedThreeStage.ofClosedOrientedManifold M).toClosedOrientedManifold = M := by
  obtain ⟨Carrier, orientation⟩ := M
  rfl

end DifferentialGeometry.Topology
