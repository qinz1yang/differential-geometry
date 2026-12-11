module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold Function Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def middleLevel : Icc (-2 : ℝ) 2 := ⟨0, by norm_num⟩

def middleSphereSlice : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.ThreeManifold.TubeDomain := fun y => (y, middleLevel)

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : DifferentialGeometry.Topology.ThreeManifold.TubeSystem M)

def _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.middleSphereSliceSmoothEmbedding : Prop :=
  IsSmoothEmbedding (𝓡 2) ((𝓡 2).prod (𝓡∂ 1)) ∞ middleSphereSlice

end TubeSystem

end DifferentialGeometry.RicciFlow.Surgery.Topology
