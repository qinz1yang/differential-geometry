module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopCornerSublevel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRawExclusion
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRegionCore

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private theorem sublevelExact_coreClosed : IsClosed (Set.range loopComplementVertex.map) :=
  loopComplementVertex.isClosedEmbedding_map.isClosed_range

theorem loopCircleSublevel_region {z : loopCircleBase}
    (hz : ∀ l : Fin 3, loopDefining l z ≤ 0) : loopCircleSection z ∈ loopCircleRegion := by
  by_contra hn
  by_cases hc : loopCircleSection z ∈ Set.range loopComplementVertex.map
  · have hlow : 3/4 ≤ cliffordHeight (loopCircleSection z) := by
      rwa [loopComplementVertex_range] at hc
    have hg : 1/8-‖z.val‖^2 ≤ 0 := hz 2
    have he : cliffordHeight (loopCircleSection z) = 3/4 := by
      linarith [loopCircleSection_height z]
    exact hn ((show loopCircleSection z ∈ loopCircleRegion ∩
        Set.range loopComplementVertex.map from by
      rwa [loopCircleRegion_core_inter, loopComplementFace_height])).1
  · have hio : loopCircleSection z ∈ interior
        (loopRawPieces ∪ Set.range loopComplementVertex.map) :=
      interior_maximal
        (fun p hp => (Set.eq_univ_iff_forall.mp loopCircleRegion_cover p).resolve_right hp)
        loopCircleRegion_compact.isClosed.isOpen_compl hn
    have hic : loopCircleSection z ∈ interior (Set.range loopComplementVertex.map)ᶜ :=
      sublevelExact_coreClosed.isOpen_compl.interior_eq.symm ▸ hc
    exact loopRawPieces_sublevel_notInterior hz
      (interior_union_inter_interior_compl_right_subset ⟨hio,hic⟩)

theorem loopCircleCornerBase_sublevel {z : loopCircleBase} :
    z ∈ loopCircleCornerBase ↔ ∀ l : Fin 3, loopDefining l z ≤ 0 := by
  constructor
  · exact loopCircleCornerBase_family
  · intro hz
    obtain ⟨q,hq,he⟩ := loopCircleSublevel_region hz
    have hqe : q = ⟨loopCircleSection z, loopCircleSection_domain z⟩ := Subtype.ext he
    rw [hqe] at hq
    change loopCircleProjection ⟨loopCircleSection z, loopCircleSection_domain z⟩
      ∈ loopCircleCornerBase at hq
    rw [loopCircleSection_projection] at hq
    exact hq

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
