module

public import DifferentialGeometry.Topology.ThreeManifold.CutCapTopology

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold Function Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def middleLevel : Icc (-2 : ℝ) 2 := ⟨0, by norm_num⟩

def middleSphereSlice : Sphere 2 → TubeDomain := fun y => (y, middleLevel)

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

def middleSphereSliceSmoothEmbedding : Prop :=
  IsSmoothEmbedding (𝓡 2) ((𝓡 2).prod (𝓡∂ 1)) ∞ middleSphereSlice

end TubeSystem

end DifferentialGeometry.RicciFlow.Surgery.Topology
