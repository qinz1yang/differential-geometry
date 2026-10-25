import DifferentialGeometry.Topology.SphereSeparation.LocalNormalForm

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

namespace EmbeddedSphereNormalChart

end EmbeddedSphereNormalChart

theorem EmbeddedSphereNormalChart.exists_connectedHalves_subset
    (c₀ : EmbeddedSphereNormalChart e x)
    {O : Set N} (hO : IsOpen O) (hxO : e x ∈ O) :
    ∃ c : EmbeddedSphereNormalChart e x, IsConnected c.positiveHalf ∧
      IsConnected c.negativeHalf ∧ c.neighborhood ⊆ O := by
  let h := c₀.normalForm
  let z₀ : EuclideanThree := h.codChart (e x)
  have hO' : IsOpen (O ∩ c₀.neighborhood) := hO.inter c₀.isOpen_neighborhood
  have hsub' : O ∩ c₀.neighborhood ⊆ h.codChart.source := fun y hy =>
    c₀.neighborhood_subset_codChart_source hy.2
  have himg : IsOpen (h.codChart '' (O ∩ c₀.neighborhood)) :=
    h.codChart.isOpen_image_of_subset_source hO' hsub'
  have hz₀ : z₀ ∈ h.codChart '' (O ∩ c₀.neighborhood) :=
    ⟨e x, ⟨hxO, c₀.image_mem_neighborhood⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 himg z₀ hz₀
  have hballTarget : Metric.ball z₀ ε ⊆ h.codChart.target := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hball hz
    rw [← hyz]
    exact h.codChart.map_source (c₀.neighborhood_subset_codChart_source hy.2)
  let O' : Set N := h.codChart.symm '' Metric.ball z₀ ε
  have hO'open : IsOpen O' :=
    h.codChart.isOpen_image_symm_of_subset_target Metric.isOpen_ball hballTarget
  have hO'sub : O' ⊆ c₀.neighborhood := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y', hy', hy'z⟩ := hball hz
    rw [← hy'z, h.codChart.left_inv (c₀.neighborhood_subset_codChart_source hy'.2)]
    exact hy'.2
  have hO'O : O' ⊆ O := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y', hy', hy'z⟩ := hball hz
    rw [← hy'z, h.codChart.left_inv (c₀.neighborhood_subset_codChart_source hy'.2)]
    exact hy'.1
  let c : EmbeddedSphereNormalChart e x := {
    normalForm := h
    neighborhood := O'
    isOpen_neighborhood := hO'open
    image_mem_neighborhood :=
      ⟨z₀, Metric.mem_ball_self hε, h.codChart.left_inv h.mem_codChart_source⟩
    neighborhood_subset_codChart_source := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      exact h.codChart.map_target (hballTarget hz)
    tangent_mem_domChart_target := fun y hy => c₀.tangent_mem_domChart_target y (hO'sub hy)
    neighborhood_inter_range_subset_image := fun _ hy =>
      c₀.neighborhood_inter_range_subset_image ⟨hO'sub hy.1, hy.2⟩ }
  refine ⟨c, ?_, ?_, fun y hy => hO'O hy⟩
  · apply EmbeddedSphereNormalChart.isConnected_positiveHalf_of_neighborhood_eq_chart_symm_ball
      c ε hε
    · simpa [c, h, z₀] using hballTarget
    · rfl
  · apply EmbeddedSphereNormalChart.isConnected_negativeHalf_of_neighborhood_eq_chart_symm_ball
      c ε hε
    · simpa [c, h, z₀] using hballTarget
    · rfl

theorem exists_normalChart_connectedHalves_subset
    {e : SphereTwo → N} (he : IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) {O : Set N} (hO : IsOpen O) (hxO : e x ∈ O) :
    ∃ c : EmbeddedSphereNormalChart e x, IsConnected c.positiveHalf ∧
      IsConnected c.negativeHalf ∧ c.neighborhood ⊆ O :=
  (Classical.choice (embeddedSphereNormalChart_nonempty he x)).exists_connectedHalves_subset hO hxO

end DifferentialGeometry.Topology.SphereSeparation
