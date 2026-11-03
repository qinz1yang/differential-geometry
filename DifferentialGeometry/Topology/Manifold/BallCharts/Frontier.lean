module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Boundary

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

private theorem frontier_image_ball_of_partialDiffeomorph
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
    (b : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞)
    (hb : closedBall (0 : E) 1 ⊆ b.source) :
    frontier (b '' ball (0 : E) 1) = b '' sphere (0 : E) 1 := by
  have hbc : ball (0 : E) 1 ⊆ b.source := ball_subset_closedBall.trans hb
  have hcl : closure (b '' ball (0 : E) 1) = b '' closedBall (0 : E) 1 := by
    have hcont := b.contMDiffOn_toFun.continuousOn.mono hb
    refine subset_antisymm ?_ ?_
    · exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall (0 : E) 1).image_of_continuousOn hcont).isClosed
    · have hcont' : ContinuousOn b (closure (ball (0 : E) 1)) := by
        simpa only [closure_ball (0 : E) one_ne_zero] using hcont
      simpa only [closure_ball (0 : E) one_ne_zero] using hcont'.image_closure
  have ho : IsOpen (b '' ball (0 : E) 1) :=
    b.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hbc
  rw [frontier, hcl, ho.interior_eq]
  refine subset_antisymm ?_ ?_
  · rintro y ⟨⟨z, hz, rfl⟩, hnot⟩
    exact ⟨z, le_antisymm hz (not_lt.mp fun h => hnot (mem_image_of_mem b h)), rfl⟩
  · rintro y ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem b (sphere_subset_closedBall hz), ?_⟩
    rintro ⟨w, hw, heq⟩
    have hwz : w = z := b.toPartialEquiv.injOn (hbc hw) (hb (sphere_subset_closedBall hz)) heq
    subst w
    exact (ne_of_lt hw) hz

theorem frontier_sdiff_iUnion_image_ball_subset
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
    (Ω : Set M) {ι : Type*} (B : ι → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞)
    (s : Finset ι) (hB : ∀ i ∈ s, closedBall (0 : E) 1 ⊆ (B i).source) :
    frontier (Ω \ ⋃ i ∈ s, B i '' ball (0 : E) 1) ⊆
      frontier Ω ∪ ⋃ i ∈ s, B i '' sphere (0 : E) 1 := by
  intro x hx
  rcases frontier_inter_subset Ω (⋃ i ∈ s, B i '' ball (0 : E) 1)ᶜ hx with h | h
  · exact Or.inl h.1
  · right
    have hx' : x ∈ frontier (⋃ i ∈ s, B i '' ball (0 : E) 1) := by
      simpa only [frontier_compl] using h.2
    obtain ⟨i, hi, hxi⟩ :=
      Set.mem_iUnion₂.mp (Finset.frontier_biUnion_subset s
        (fun i => B i '' ball (0 : E) 1) hx')
    exact Set.mem_iUnion₂.mpr
      ⟨i, hi, (frontier_image_ball_of_partialDiffeomorph (B i) (hB i hi)) ▸ hxi⟩

end DifferentialGeometry.Topology
