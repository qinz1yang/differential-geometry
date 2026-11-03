module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

@[expose] public section

open Set Metric

namespace OpenPartialHomeomorph

theorem exists_pos_closedBall_subset_of_compact_chart
    {X P F : Type*} [TopologicalSpace X] [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph X (P × F))
    (hzero : (univ : Set P) ×ˢ ({0} : Set F) ⊆ e.target)
    {W : Set X} (hW : IsOpen W)
    (hKW : e.symm '' ((univ : Set P) ×ˢ ({0} : Set F)) ⊆ W) :
    ∃ δ > 0, (univ : Set P) ×ˢ closedBall (0 : F) δ ⊆ e.target ∧
      e.symm '' ((univ : Set P) ×ˢ closedBall (0 : F) δ) ⊆ W := by
  let N := e.target ∩ e.symm ⁻¹' W
  have hN : IsOpen N := e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
  have hzeroN : (univ : Set P) ×ˢ ({0} : Set F) ⊆ N := by
    intro p hp
    exact ⟨hzero hp, hKW (mem_image_of_mem _ hp)⟩
  obtain ⟨A, B, _, hB, hA, hB0, hAB⟩ := generalized_tube_lemma
    (isCompact_univ (X := P)) (isCompact_singleton (x := (0 : F))) hN hzeroN
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp hB 0 (hB0 (mem_singleton _))
  have hhalf : 0 < δ / 2 := half_pos hδ
  refine ⟨δ / 2, hhalf, ?_, ?_⟩
  · intro p hp
    have hpB : p.2 ∈ ball (0 : F) δ :=
      mem_ball_zero_iff.mpr (by
        have := mem_closedBall_zero_iff.mp hp.2
        linarith)
    exact (hAB ⟨hA hp.1, hδB hpB⟩).1
  · rintro x ⟨p, hp, rfl⟩
    have hpB : p.2 ∈ ball (0 : F) δ :=
      mem_ball_zero_iff.mpr (by
        have := mem_closedBall_zero_iff.mp hp.2
        linarith)
    exact (hAB ⟨hA hp.1, hδB hpB⟩).2

end OpenPartialHomeomorph
