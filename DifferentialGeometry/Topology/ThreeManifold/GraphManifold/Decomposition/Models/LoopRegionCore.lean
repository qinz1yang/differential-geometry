module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopCoreFace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRegion

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem loopCircleRegion_core_inter :
    loopCircleRegion ∩ Set.range loopComplementVertex.map = loopComplementFace := by
  ext p
  rw [loopComplementFace_height]
  constructor
  · rintro ⟨hr, hc⟩
    rw [loopCircleRegion_shell_fills] at hr
    rcases hr with hs | hf
    · rw [loopComplementVertex_range] at hc
      exact le_antisymm hs.2 hc
    · obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.mp hf
      have hsource : q ∈ (standardLoopBallHandleCycle.rimChart
          ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).source :=
        (standardLoopBallHandleCycle.rim_source _ b).mpr (loopCornerFill_source hq.2)
      exact False.elim (Set.disjoint_left.mp (loopRim_core_disjoint b)
        ((standardLoopBallHandleCycle.rimChart
          ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).map_source hsource) hc)
  · intro hp
    constructor
    · rw [loopCircleRegion_shell_fills]
      exact Or.inl ⟨by rw [hp]; norm_num, le_of_eq hp⟩
    · rw [loopComplementVertex_range]
      exact hp.ge

theorem loopCircleRegion_core_disjoint :
    Disjoint (interior loopCircleRegion) (interior (Set.range loopComplementVertex.map)) := by
  apply Set.disjoint_left.mpr
  intro p hr hc
  have hf : p ∈ loopComplementFace := by
    rw [← loopCircleRegion_core_inter]
    exact ⟨interior_subset hr, interior_subset hc⟩
  rw [loopComplementFace_frontier] at hf
  exact hf.2 hc

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
