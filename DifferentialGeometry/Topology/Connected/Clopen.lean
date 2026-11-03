module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem eq_of_isCompact_of_isOpen_inter {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {X K T : Set Y}
    (hX : IsConnected X) (hK : IsCompact K) (hKne : K.Nonempty) (hKX : K ⊆ X)
    (hT : IsOpen T) (hKT : K ⊆ T) (hTK : X ∩ T ⊆ K) : K = X := by
  have hKc : IsClosed K := hK.isClosed
  have hTc : IsClosed Tᶜ := isClosed_compl_iff.mpr hT
  have hcover : X ⊆ K ∪ Tᶜ := by
    intro x hxX
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr fun hxT => hxK (hTK ⟨hxX, hxT⟩)
  have hdisj : Disjoint K Tᶜ := Set.disjoint_left.2 fun x hxK hxT => hxT (hKT hxK)
  have hempty : X ∩ (K ∩ Tᶜ) = ∅ := by
    rw [hdisj.inter_eq, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hX.isPreconnected
      K Tᶜ hKc hTc hcover hempty with hXK | hXT
  · exact hKX.antisymm hXK
  · obtain ⟨x, hxK⟩ := hKne
    exact (hXT (hKX hxK) (hKT hxK)).elim

end DifferentialGeometry.Topology
