module

public import DifferentialGeometry.Topology.Manifold.SubmersionOpenMap
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleRegion

universe u
variable {W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u}}

theorem isOpenMap_proj_of_submersion (R : CircleRegion W) : IsOpenMap R.proj := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨a, ha, rfl⟩
  have haV : a ∈ TopologicalSpace.Opens.comap R.proj (R.neighborhood (R.proj a)) := by
    rw [TopologicalSpace.Opens.mem_comap]
    exact R.mem_neighborhood _
  have hU' : IsOpen (Subtype.val ⁻¹' U :
      Set (TopologicalSpace.Opens.comap R.proj (R.neighborhood (R.proj a)))) :=
    hU.preimage continuous_subtype_val
  have h1 := (R.trivialization (R.proj a)).toHomeomorph.isOpenMap _ hU'
  have hp : IsOpenMap (Prod.fst : (R.neighborhood (R.proj a)) × Circle →
      R.neighborhood (R.proj a)) :=
    isOpenMap_fst
  have h2 := hp _ h1
  have h3 := (R.neighborhood (R.proj a)).isOpen.isOpenMap_subtype_val _ h2
  refine ⟨_, ?_, h3, ?_⟩
  · rintro z ⟨v, ⟨p, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    exact ⟨q.val, hq, (R.projection_trivialization _ q).symm⟩
  · exact ⟨_, ⟨_, ⟨⟨a, haV⟩, ha, rfl⟩, rfl⟩, R.projection_trivialization _ _⟩

theorem proj_map_nhds_of_submersion (R : CircleRegion W) (x : R.domain) :
    map R.proj (𝓝 x) = 𝓝 (R.proj x) :=
  le_antisymm R.proj.continuous.continuousAt
    (R.isOpenMap_proj_of_submersion.nhds_le x)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CircleRegion
