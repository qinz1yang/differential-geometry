module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_pos_uniform_le_of_compact_open_cover
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (U : M → Set M) (S : M → ℝ) (hU : ∀ α, IsOpen (U α))
    (hmem : ∀ α, α ∈ U α) (hS : ∀ α, 0 < S α) :
    ∃ T : ℝ, 0 < T ∧ ∀ x : M, ∃ α : M, x ∈ U α ∧ T ≤ S α := by
  classical
  have hCover : (Set.univ : Set M) ⊆ ⋃ α : M, U α := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨Sfin, hSfin⟩ :=
    isCompact_univ.elim_finite_subcover U hU hCover
  rcases Sfin.eq_empty_or_nonempty with hSempty | hSnonempty
  · refine ⟨1, one_pos, ?_⟩
    intro x
    have hx : x ∈ ⋃ α ∈ Sfin, U α := hSfin (Set.mem_univ x)
    rw [hSempty] at hx
    simp at hx
  · let T : ℝ := Sfin.image S |>.min' (by
      rw [Finset.image_nonempty]
      exact hSnonempty)
    have hTpos : 0 < T := by
      have hmem' : T ∈ Sfin.image S := Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmem' with ⟨α, _, hα⟩
      rw [← hα]
      exact hS α
    have hTle : ∀ α ∈ Sfin, T ≤ S α := by
      intro α hα
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨α, hα, rfl⟩)
    refine ⟨T, hTpos, ?_⟩
    intro x
    have hx : x ∈ ⋃ α ∈ Sfin, U α := hSfin (Set.mem_univ x)
    rcases Set.mem_iUnion₂.mp hx with ⟨α, hα, hxU⟩
    exact ⟨α, hxU, hTle α hα⟩

end DifferentialGeometry.Topology
