module

public import DifferentialGeometry.Topology.SphereSeparation.LocalNormalForm

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

variable {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
  {e : SphereTwo → N} {x : SphereTwo}

theorem not_both_normalHalves_subset_of_twoSidedCover
    {B D : Set N} (hBd : Disjoint B D)
    (hunion : B ∪ D = (Set.range e)ᶜ)
    (hBcl : closure B = B ∪ Set.range e)
    (hDcl : closure D = D ∪ Set.range e)
    (c : EmbeddedSphereNormalChart e x) :
    ¬ (c.positiveHalf ⊆ B ∧ c.negativeHalf ⊆ B) ∧
      ¬ (c.positiveHalf ⊆ D ∧ c.negativeHalf ⊆ D) := by
  have hBsub : B ⊆ (Set.range e)ᶜ := by
    rw [← hunion]; exact Set.subset_union_left
  have hDsub : D ⊆ (Set.range e)ᶜ := by
    rw [← hunion]; exact Set.subset_union_right
  have key : ∀ {S T : Set N}, (c.positiveHalf ⊆ S) → (c.negativeHalf ⊆ S) →
      T ⊆ (Set.range e)ᶜ → Disjoint S T → T ∩ c.neighborhood = ∅ := by
    intro S T hp hn hTsub hST
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzT, hzN⟩
    have hzhalves : z ∈ c.positiveHalf ∪ c.negativeHalf := by
      rw [← c.neighborhood_diff_range_eq_halves]
      exact ⟨hzN, fun h => hTsub hzT h⟩
    rcases hzhalves with h | h
    · exact hST.le_bot ⟨hp h, hzT⟩
    · exact hST.le_bot ⟨hn h, hzT⟩
  constructor
  · rintro ⟨hp, hn⟩
    have hemp : D ∩ c.neighborhood = ∅ := key hp hn hDsub hBd
    have hsub : D ⊆ (c.neighborhood)ᶜ := fun z hz hzN =>
      Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, hzN⟩
    have hcl : closure D ⊆ (c.neighborhood)ᶜ :=
      closure_minimal hsub c.isOpen_neighborhood.isClosed_compl
    have : e x ∈ closure D := by rw [hDcl]; exact Or.inr ⟨x, rfl⟩
    exact (hcl this) c.image_mem_neighborhood
  · rintro ⟨hp, hn⟩
    have hemp : B ∩ c.neighborhood = ∅ := key hp hn hBsub hBd.symm
    have hsub : B ⊆ (c.neighborhood)ᶜ := fun z hz hzN =>
      Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, hzN⟩
    have hcl : closure B ⊆ (c.neighborhood)ᶜ :=
      closure_minimal hsub c.isOpen_neighborhood.isClosed_compl
    have : e x ∈ closure B := by rw [hBcl]; exact Or.inr ⟨x, rfl⟩
    exact (hcl this) c.image_mem_neighborhood

theorem EmbeddedSphereNormalChart.exists_connectedHalves_subset
    (c₀ : EmbeddedSphereNormalChart e x)
    {O : Set N} (hO : IsOpen O) (hxO : e x ∈ O) :
    ∃ c : EmbeddedSphereNormalChart e x, IsConnected c.positiveHalf ∧
      IsConnected c.negativeHalf ∧ c.neighborhood ⊆ O := by
  let g : DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart
      (m := 2) e x :=
    { normalForm := c₀.normalForm
      neighborhood := c₀.neighborhood
      isOpen_neighborhood := c₀.isOpen_neighborhood
      image_mem_neighborhood := c₀.image_mem_neighborhood
      neighborhood_subset_codChart_source := c₀.neighborhood_subset_codChart_source
      tangent_mem_domChart_target := c₀.tangent_mem_domChart_target
      neighborhood_inter_range_subset_image := c₀.neighborhood_inter_range_subset_image }
  obtain ⟨c, hpos, hneg, hcO⟩ := g.exists_connectedHalves_subset (x := x) hO hxO
  let c' : EmbeddedSphereNormalChart e x :=
    { normalForm := c.normalForm
      neighborhood := c.neighborhood
      isOpen_neighborhood := c.isOpen_neighborhood
      image_mem_neighborhood := c.image_mem_neighborhood
      neighborhood_subset_codChart_source := c.neighborhood_subset_codChart_source
      tangent_mem_domChart_target := c.tangent_mem_domChart_target
      neighborhood_inter_range_subset_image := c.neighborhood_inter_range_subset_image }
  refine ⟨c', ?_, ?_, ?_⟩
  · simpa [c', g, EmbeddedSphereNormalChart.positiveHalf,
      EmbeddedSphereNormalChart.normalCoordinate,
      DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.positiveHalf,
      DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.normalCoordinate]
      using hpos
  · simpa [c', g, EmbeddedSphereNormalChart.negativeHalf,
      EmbeddedSphereNormalChart.normalCoordinate,
      DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.negativeHalf,
      DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.normalCoordinate]
      using hneg
  · simpa [c'] using hcO


theorem exists_normalChart_connectedHalves_subset
    {e : SphereTwo → N} (he : IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) {O : Set N} (hO : IsOpen O) (hxO : e x ∈ O) :
    ∃ c : EmbeddedSphereNormalChart e x, IsConnected c.positiveHalf ∧
      IsConnected c.negativeHalf ∧ c.neighborhood ⊆ O :=
  (Classical.choice (embeddedSphereNormalChart_nonempty he x)).exists_connectedHalves_subset hO hxO

end DifferentialGeometry.Topology.SphereSeparation
