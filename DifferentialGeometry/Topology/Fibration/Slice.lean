module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Basic

@[expose] public section

noncomputable section

open Set Function

namespace DifferentialGeometry.Topology

theorem range_slice_eq_fibre {M H G : Type*} {k : ℕ} {f : M → H} {X : Set M}
    {σ : EuclideanSpace ℝ (Fin k) → H} {φ : EuclideanSpace ℝ (Fin k) × G → M} {y : H}
    (h0 : σ 0 = y) (hσ : Injective σ) (hr : range φ = X ∩ f ⁻¹' range σ)
    (hf : ∀ x z, f (φ (x, z)) = σ x) : range (fun z => φ (0, z)) = X ∩ f ⁻¹' {y} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    have hmem : φ (0, z) ∈ range φ := mem_range_self _
    rw [hr] at hmem
    exact ⟨hmem.1, by rw [mem_preimage, mem_singleton_iff, hf, h0]⟩
  · rintro ⟨hX, hy⟩
    rw [mem_preimage, mem_singleton_iff] at hy
    have hmem : p ∈ X ∩ f ⁻¹' range σ := ⟨hX, ⟨0, by rw [h0, hy]⟩⟩
    rw [← hr] at hmem
    obtain ⟨⟨x, z⟩, rfl⟩ := hmem
    have hx : x = 0 := hσ (by rw [← hf x z, hy, h0])
    subst hx
    exact ⟨z, rfl⟩

end DifferentialGeometry.Topology
