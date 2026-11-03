module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem exists_meet_of_isConnected_preimage {M M' D : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace D] [T2Space M'] [CompactSpace D] [ConnectedSpace D]
    (p : M' → M) (f : D → M) (f' : D → M') (hf' : Continuous f')
    (hlift : ∀ z, p (f' z) = f z)
    (tau : M' → M') (htau : Continuous tau) (hproj : ∀ x, p (tau x) = p x)
    (hfib : ∀ x y, p x = p y → y = x ∨ y = tau x)
    (hconn : IsConnected (p ⁻¹' range f)) :
    ∃ x y : D, f' x = tau (f' y) := by
  have hC1 : IsClosed (range f') := (isCompact_range hf').isClosed
  have hC2 : IsClosed (range (tau ∘ f')) :=
    (isCompact_range (htau.comp hf')).isClosed
  have hmem : ∀ z : D, f' z ∈ p ⁻¹' range f := fun z => ⟨z, (hlift z).symm⟩
  have hmem' : ∀ z : D, tau (f' z) ∈ p ⁻¹' range f := fun z => by
    rw [mem_preimage, hproj]
    exact hmem z
  have hcover : p ⁻¹' range f ⊆ range f' ∪ range (tau ∘ f') := by
    intro u hu
    obtain ⟨z, hz⟩ := hu
    rcases hfib (f' z) u ((hlift z).trans hz) with h | h
    · exact Or.inl ⟨z, h.symm⟩
    · exact Or.inr ⟨z, h.symm⟩
  let d0 : D := Classical.choice (inferInstance : Nonempty D)
  obtain ⟨u, hu, hu1, hu2⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected _ _ hC1 hC2 hcover
    ⟨f' d0, hmem _, ⟨d0, rfl⟩⟩ ⟨tau (f' d0), hmem' _, ⟨d0, rfl⟩⟩
  obtain ⟨x, rfl⟩ := hu1
  obtain ⟨y, hy⟩ := hu2
  exact ⟨x, y, hy.symm⟩

end DifferentialGeometry.Topology
