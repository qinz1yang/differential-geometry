module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace

namespace DifferentialGeometry.Topology

theorem exists_mem_connectedComponent_of_monotone_cover {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] {V : ℕ → Opens Y} (hmono : Monotone V)
    (hcover : ∀ x : Y, ∃ k, x ∈ V k) (x y : Y) (k₀ : ℕ) :
    ∃ k, k₀ ≤ k ∧ ∃ (hx : x ∈ V k) (hy : y ∈ V k),
      (⟨y, hy⟩ : V k) ∈ connectedComponent (⟨x, hx⟩ : V k) := by
  let γ := PathConnectedSpace.somePath x y
  have hcpt : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨k₁, hk₁⟩ := hcpt.elim_directed_cover (fun k => (V k : Set Y)) (fun k => (V k).isOpen)
    (fun z _ => mem_iUnion.mpr (hcover z)) hmono.directed_le
  set k := max k₀ k₁
  have hsub : range γ ⊆ V k := hk₁.trans (hmono (le_max_right _ _))
  have hx : x ∈ V k := hsub ⟨0, γ.source⟩
  have hy : y ∈ V k := hsub ⟨1, γ.target⟩
  refine ⟨k, le_max_left _ _, hx, hy, ?_⟩
  let S : Set (V k) := Subtype.val ⁻¹' range γ
  have hS : IsPreconnected S := by
    apply (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
    have himg : Subtype.val '' S = range γ := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
    exact himg.symm ▸ isPreconnected_range γ.continuous
  exact hS.subset_connectedComponent (show (⟨x, hx⟩ : V k) ∈ S from ⟨0, γ.source⟩)
    (show (⟨y, hy⟩ : V k) ∈ S from ⟨1, γ.target⟩)

end DifferentialGeometry.Topology
