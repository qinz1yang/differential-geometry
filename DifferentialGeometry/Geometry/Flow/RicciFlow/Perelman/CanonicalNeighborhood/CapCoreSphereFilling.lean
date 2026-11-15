module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
public import DifferentialGeometry.Topology.ThreeManifold.SphereFilling
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallSource
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapSphereFilling
public import DifferentialGeometry.Topology.ThreeManifold.SphereInsideBall

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

theorem CapCore.exists_compact_side_of_sphere_embedding
    {U : Set M} (cap : CapCore U)
    (e : Sphere 2 → M) (he : IsSmoothEmbedding SphereModel Topology.Manifold.ThreeSpaceModel ∞ e)
    (hinside : range e ⊆ interior U) :
    ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range e ∧ K ⊆ interior U := by
  obtain ⟨K, _, hcompact, hreg, hfront, hsubset⟩ :=
    DifferentialGeometry.Geometry.Neck.CapCore.exists_cap_core_side_of_sphere_embedding cap e he hinside
  exact ⟨K, hcompact, hreg, hfront, hsubset⟩

end DifferentialGeometry.Geometry.Neck
