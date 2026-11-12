module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem isCompact_of_finite_strict_witness {M ι : Type*} [TopologicalSpace M] [CompactSpace M]
    [Finite ι] {S K : Set M} (hK : IsClosed K) (hSK : S ⊆ K) (v u : ι → M → ℝ)
    (hv : ∀ i, Continuous (v i)) (hu : ∀ i, Continuous (u i)) (R c : ι → ℝ)
    (hwit : ∀ x ∈ S, ∃ i, v i x = R i ∧ |u i x| < c i)
    (hrepl : ∀ x ∈ K, ∀ i, v i x = R i → |u i x| ≤ c i → x ∈ S) : IsCompact S := by
  have heq : S = K ∩ ⋃ i, {x | v i x = R i ∧ |u i x| ≤ c i} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, h1, h2⟩ := hwit x hx
      exact ⟨hSK hx, mem_iUnion.mpr ⟨i, h1, h2.le⟩⟩
    · rintro ⟨hxK, hx⟩
      obtain ⟨i, h1, h2⟩ := mem_iUnion.mp hx
      exact hrepl x hxK i h1 h2
  have hclosed : IsClosed (K ∩ ⋃ i, {x | v i x = R i ∧ |u i x| ≤ c i}) :=
    hK.inter (isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (hv i) continuous_const).inter (isClosed_le (hu i).abs continuous_const))
  rw [heq]
  exact hclosed.isCompact

end DifferentialGeometry.Topology
