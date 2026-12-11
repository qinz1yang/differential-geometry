module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Homotopy.LoopModel

@[expose] public section

noncomputable section

open Set Function Relation
open scoped Manifold ContDiff

open DifferentialGeometry.Topology.Homotopy.LoopModel
namespace DifferentialGeometry.Topology.Manifold

abbrev ThreeBall := Metric.closedBall (0 : ThreeSpace) 1

def sphereToThreeBall : C(Sphere 2, ThreeBall) :=
  ⟨fun x => ⟨x.1, le_of_eq x.2⟩, continuous_subtype_val.subtype_mk _⟩

end DifferentialGeometry.Topology.Manifold
