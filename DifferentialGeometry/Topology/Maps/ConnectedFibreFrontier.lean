import DifferentialGeometry.Topology.Maps.SaturatedFaces

set_option autoImplicit false
open Set Filter Topology

namespace DifferentialGeometry.Topology

theorem exists_mem_frontier_of_mem_frontier_image {Y W B : Type*} [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace B] [CompactSpace Y] [T2Space W] {ι : B → W}
    (hι : Topology.IsEmbedding ι) {π : Y → W} (hπ : Continuous π) {T : Y → ℝ} (hT : Continuous T)
    {L : ℝ} {M : Set Y} (D : B → Set Y)
    (hD : ∀ c, D c = {y | π y = ι c ∧ T y ≤ L}) (hconn : ∀ c, IsPreconnected (D c))
    (hne : ∀ c, (D c).Nonempty) (hC : IsCompact {c | (D c ∩ M).Nonempty}) {c₀ : B}
    (hc₀ : c₀ ∈ frontier {c | (D c ∩ M).Nonempty}) : (D c₀ ∩ frontier M).Nonempty := by
  by_contra hno
  have hdisj : Disjoint (D c₀) (frontier M) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hno)
  rcases isPreconnected_subset_interior_or_subset_compl_closure (hconn c₀) hdisj with h | h
  · have hFc : IsClosed {y : Y | T y ≤ L ∧ y ∉ interior M} :=
      (isClosed_le hT continuous_const).inter isOpen_interior.isClosed_compl
    have hGc : IsClosed (π '' {y : Y | T y ≤ L ∧ y ∉ interior M}) :=
      (hFc.isCompact.image hπ).isClosed
    have hc₀G : ι c₀ ∈ (π '' {y : Y | T y ≤ L ∧ y ∉ interior M})ᶜ := by
      rintro ⟨y, ⟨hy1, hy2⟩, hyπ⟩
      exact hy2 (h (by rw [hD]; exact ⟨hyπ, hy1⟩))
    have hsub : ι ⁻¹' (π '' {y : Y | T y ≤ L ∧ y ∉ interior M})ᶜ ⊆
        {c : B | (D c ∩ M).Nonempty} := by
      intro c hc
      obtain ⟨y, hy⟩ := hne c
      have hy' := hy
      rw [hD] at hy'
      have hyi : y ∈ interior M := by
        by_contra hyi
        exact hc ⟨y, ⟨hy'.2, hyi⟩, hy'.1⟩
      exact ⟨y, hy, interior_subset hyi⟩
    have hint : c₀ ∈ interior {c : B | (D c ∩ M).Nonempty} :=
      mem_interior.mpr ⟨_, hsub, hGc.isOpen_compl.preimage hι.continuous, hc₀G⟩
    exact hc₀.2 hint
  · have hCcl : IsClosed {c : B | (D c ∩ M).Nonempty} := by
      have h1 : IsClosed (ι '' {c : B | (D c ∩ M).Nonempty}) :=
        (hC.image hι.continuous).isClosed
      have h2 : ι ⁻¹' (ι '' {c : B | (D c ∩ M).Nonempty}) =
          {c : B | (D c ∩ M).Nonempty} :=
        hι.injective.preimage_image _
      rw [← h2]
      exact h1.preimage hι.continuous
    have hc₀C : c₀ ∈ {c : B | (D c ∩ M).Nonempty} := hCcl.closure_eq ▸ hc₀.1
    obtain ⟨y, hyD, hyM⟩ := hc₀C
    exact h hyD (subset_closure hyM)

end DifferentialGeometry.Topology
