module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.Opens

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_lebesgue_number_preimage_ball {M : Type*} [TopologicalSpace M]
    {n : ℕ} {V : Fin n → TopologicalSpace.Opens M} [CompactSpace M] {ε : M → ℂ}
    (hε : _root_.Topology.IsEmbedding ε) (hcov : ∀ y, ∃ i, y ∈ V i) :
    ∃ δ > 0, ∀ y, ∃ i, ε ⁻¹' Metric.ball (ε y) δ ⊆ V i := by
  have hc : ∀ i, ∃ t : Set ℂ, IsOpen t ∧ ε ⁻¹' t = V i := fun i =>
    hε.isInducing.isOpen_iff.mp (V i).isOpen
  choose c hco hcV using hc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_range hε.continuous) hco
    (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨i, hi⟩ := hcov y
      have hi' : y ∈ (V i : Set M) := hi
      rw [← hcV i] at hi'
      exact mem_iUnion.mpr ⟨i, hi'⟩)
  refine ⟨δ, hδ, fun y => ?_⟩
  obtain ⟨i, hi⟩ := hball (ε y) (mem_range_self y)
  refine ⟨i, fun y' hy' => ?_⟩
  rw [← hcV i]
  exact hi hy'

end DifferentialGeometry.Topology
