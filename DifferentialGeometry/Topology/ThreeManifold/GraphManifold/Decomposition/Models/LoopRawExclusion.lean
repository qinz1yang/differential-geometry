module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopDefiningFamily
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopPieceInteriors
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRawRim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRawSublevel

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private local instance rawExclusion_diskCharts : ChartedSpace (EuclideanHalfSpace 2)
    (ClosedCell 2) := DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

theorem loopRawPieces_single : loopRawPieces =
    Set.range (standardLoopBallHandleCycle.ball ⟨0, standardLoopBallHandleCycle.len_pos⟩).map ∪
    Set.range (standardLoopBallHandleCycle.handle
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).map := by
  ext p
  constructor
  · rintro (hb | hh)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hb
      rw [standardLoopBallHandleCycle_fin_eq_zero k] at hk
      exact Or.inl hk
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hh
      rw [standardLoopBallHandleCycle_fin_eq_zero k] at hk
      exact Or.inr hk
  · rintro (hb | hh)
    · exact Or.inl (mem_iUnion.mpr ⟨⟨0, standardLoopBallHandleCycle.len_pos⟩,hb⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨0, standardLoopBallHandleCycle.len_pos⟩,hh⟩)

theorem loopRawPieces_closed : IsClosed loopRawPieces := by
  rw [loopRawPieces_single]
  apply IsClosed.union
  · exact (standardLoopBallHandleCycle.ball
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).isClosedEmbedding_map.isClosed_range
  · exact (isCompact_range (standardLoopBallHandleCycle.handle
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).smooth.continuous).isClosed

theorem loopRawPieces_sublevel_notInterior {z : loopCircleBase}
    (hz : ∀ l : Fin 3, loopDefining l z ≤ 0) : loopCircleSection z ∉ interior loopRawPieces := by
  intro hp
  have hb : loopBallDefining z ≤ 0 := hz 1
  have hh : loopHandleDefining z ≤ 0 := hz 0
  have hbc : IsClosed (Set.range (standardLoopBallHandleCycle.ball
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).map) :=
    (standardLoopBallHandleCycle.ball
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).isClosedEmbedding_map.isClosed_range
  have hhc : IsClosed (Set.range (standardLoopBallHandleCycle.handle
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).map) :=
    (isCompact_range (standardLoopBallHandleCycle.handle
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).smooth.continuous).isClosed
  have hpu := hp
  rw [loopRawPieces_single] at hpu
  by_cases hbm : loopCircleSection z ∈ Set.range (standardLoopBallHandleCycle.ball
      ⟨0, standardLoopBallHandleCycle.len_pos⟩).map
  · by_cases hhm : loopCircleSection z ∈ Set.range (standardLoopBallHandleCycle.handle
        ⟨0, standardLoopBallHandleCycle.len_pos⟩).map
    · have hb0 := le_antisymm hb (loopBallDefining_raw hbm)
      have hh0 := le_antisymm hh (loopHandleDefining_raw hhm)
      obtain ⟨b,rfl⟩ := loopHandleBall_common_center z hh0 hb0
      have hs : (0,0) ∈ rimBox 2 := by constructor <;> norm_num
      rw [loopCircleSection_rim b hs] at hp
      exact loopRaw_rimCenter_notInterior b 1 hp
    · have hic : loopCircleSection z ∈ interior (Set.range (standardLoopBallHandleCycle.handle
          ⟨0, standardLoopBallHandleCycle.len_pos⟩).map)ᶜ := by
        rw [hhc.isOpen_compl.interior_eq]
        exact hhm
      have hbi := interior_union_inter_interior_compl_right_subset ⟨hpu,hic⟩
      exact (not_lt_of_ge hb) (loopBallDefining_ballInterior hbi)
  · have hic : loopCircleSection z ∈ interior (Set.range (standardLoopBallHandleCycle.ball
        ⟨0, standardLoopBallHandleCycle.len_pos⟩).map)ᶜ := by
      rw [hbc.isOpen_compl.interior_eq]
      exact hbm
    have hhi := interior_union_inter_interior_compl_left_subset ⟨hpu,hic⟩
    exact (not_lt_of_ge hh) (loopHandleDefining_handleInterior hhi)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
