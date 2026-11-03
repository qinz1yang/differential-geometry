module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRegion
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CoreBoundary

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem loopSolidTorus_interior_height {p : SphereCarrier.{0}}
    (hp : p ∈ interior solidTorusSet.{0}) : cliffordHeight p < 0 := by
  have hfr := DifferentialGeometry.Geometry.Collapse.frontier_sublevel_eq_level_of_regular
    (I := 𝓡 3)
    contMDiff_cliffordHeight.continuous (c := 0) fun q hq =>
      ⟨contMDiff_cliffordHeight.contMDiffAt.of_le (by norm_num),
        cliffordHeight_regular q hq⟩
  have hmem : p ∈ solidTorusSet.{0} := interior_subset hp
  have hle : cliffordHeight p ≤ 0 := hmem
  have hnot : p ∉ frontier solidTorusSet.{0} :=
    Set.disjoint_left.mp disjoint_interior_frontier hp
  change p ∉ frontier {x | cliffordHeight x ≤ 0} at hnot
  rw [hfr] at hnot
  exact lt_of_le_of_ne hle hnot

theorem loopCircleRegion_rim_interior (b : Bool) (θ : Circle) {v : ℝ × ℝ}
    (hv : v ∈ rimBox 2) :
    standardLoopBallHandleCycle.rimChart ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (θ, v)
      ∈ interior loopCircleRegion ↔ 0 < v.1 ∧ 0 < v.2 := by
  have hi : (standardLoopBallHandleCycle.rimChart
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).toOpenPartialHomeomorph.IsImage
      (Set.univ ×ˢ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) loopCircleRegion := by
    rintro ⟨a, w⟩ hq
    have hqs : w ∈ rimBox 2 := (standardLoopBallHandleCycle.rim_source
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).mp hq
    simpa only [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
      mem_prod, mem_univ, true_and, mem_Ici] using
      loopCircleRegion_rim b a hqs
  have hsource : (θ, v) ∈ (standardLoopBallHandleCycle.rimChart
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).source :=
    (standardLoopBallHandleCycle.rim_source _ b).mpr hv
  have hh := hi.interior hsource
  simpa only [interior_prod_eq, interior_univ, interior_prod_eq, interior_Ici,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
    mem_prod, mem_univ, true_and, mem_Ioi] using hh

theorem loopCircleRegion_raw_disjoint : Disjoint (interior loopCircleRegion)
    (interior ((⋃ k, Set.range (standardLoopBallHandleCycle.ball k).map) ∪
      ⋃ k, Set.range (standardLoopBallHandleCycle.handle k).map)) := by
  have hsub : ((⋃ k, Set.range (standardLoopBallHandleCycle.ball k).map) ∪
      ⋃ k, Set.range (standardLoopBallHandleCycle.handle k).map) ⊆ solidTorusSet.{0} := by
    rw [← standardLoopBallHandleCycle_union, standardLoopBallHandleCycle.range_union_eq]
    exact subset_union_left
  apply Set.disjoint_left.mpr
  intro p hr hp
  have hneg := loopSolidTorus_interior_height (interior_mono hsub hp)
  have hm := interior_subset hr
  rw [loopCircleRegion_shell_fills] at hm
  rcases hm with hs | hf
  · exact (not_le_of_gt hneg) hs.1
  · obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.mp hf
    have hqs := loopCornerFill_source hq.2
    have hpos := (loopCircleRegion_rim_interior b q.1 hqs).mp hr
    have hsource : q ∈ (standardLoopBallHandleCycle.rimChart
        ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).source :=
      (standardLoopBallHandleCycle.rim_source _ b).mpr hqs
    exact standardLoopBallHandleCycle.rim_quadrant _ b q hsource hpos.1 hpos.2
      (interior_subset hp)

theorem loopCircleRegion_ball_disjoint (k : Fin standardLoopBallHandleCycle.len) :
    Disjoint (interior loopCircleRegion)
      (interior (Set.range (standardLoopBallHandleCycle.ball k).map)) :=
  loopCircleRegion_raw_disjoint.mono_right
    (interior_mono fun _ hp => Or.inl (mem_iUnion.mpr ⟨k, hp⟩))

theorem loopCircleRegion_handle_disjoint (k : Fin standardLoopBallHandleCycle.len) :
    Disjoint (interior loopCircleRegion)
      (interior (Set.range (standardLoopBallHandleCycle.handle k).map)) :=
  loopCircleRegion_raw_disjoint.mono_right
    (interior_mono fun _ hp => Or.inr (mem_iUnion.mpr ⟨k, hp⟩))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
