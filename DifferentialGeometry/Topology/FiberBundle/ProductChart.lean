module

public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Defs.Induced

@[expose] public section

noncomputable section

open Set Function Topology

namespace DifferentialGeometry.Topology

theorem exists_open_image_of_product_chart {E Q Wt H : Type*} [TopologicalSpace E]
    [TopologicalSpace Q] [TopologicalSpace Wt] [TopologicalSpace H] {X : Set Wt} {f : Wt → H}
    {B : Set H} (σ : E → H) (φ : E × Q → Wt) (O : Set H) (x0 : E)
    (hσ : IsEmbedding σ) (hO : IsOpen O) (hσr : range σ = B ∩ O) (hφc : Continuous φ)
    (hφr : range φ = X ∩ f ⁻¹' range σ) (hφf : ∀ x z, f (φ (x, z)) = σ x)
    {U' : Set Wt} (hU' : IsOpen U') {q : Wt} (hqX : q ∈ X) (hqy : f q = σ x0)
    (hqU : q ∈ U') : ∃ V : Set H, IsOpen V ∧ f q ∈ V ∧ V ∩ B ⊆ f '' (X ∩ U') := by
  have hqr : q ∈ range φ := by
    rw [hφr]
    exact ⟨hqX, ⟨x0, hqy.symm⟩⟩
  obtain ⟨⟨x1, z1⟩, rfl⟩ := hqr
  have hopen : IsOpen (φ ⁻¹' U') := hU'.preimage hφc
  obtain ⟨N, M, hN, hM, hx1N, hz1M, hsub⟩ := isOpen_prod_iff.mp hopen x1 z1 hqU
  obtain ⟨V0, hV0, hV0N⟩ := hσ.isInducing.isOpen_iff.mp hN
  have hV0' : V0 ∩ range σ = σ '' N := by
    ext y
    constructor
    · rintro ⟨hy, x, rfl⟩
      exact ⟨x, by rw [← hV0N]; exact hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by have := hV0N ▸ hx; exact this, x, rfl⟩
  refine ⟨V0 ∩ O, hV0.inter hO, ⟨?_, ?_⟩, ?_⟩
  · have : σ x1 ∈ V0 ∩ range σ := by
      rw [hV0']
      exact ⟨x1, hx1N, rfl⟩
    rw [hφf x1 z1]
    exact this.1
  · rw [hφf x1 z1]
    have : σ x1 ∈ range σ := mem_range_self x1
    rw [hσr] at this
    exact this.2
  · rintro y ⟨⟨hyV, hyO⟩, hyB⟩
    have hyr : y ∈ range σ := by
      rw [hσr]
      exact ⟨hyB, hyO⟩
    have hyN : y ∈ σ '' N := by
      rw [← hV0']
      exact ⟨hyV, hyr⟩
    obtain ⟨x, hxN, rfl⟩ := hyN
    refine ⟨φ (x, z1), ⟨?_, ?_⟩, hφf x z1⟩
    · have : φ (x, z1) ∈ range φ := mem_range_self _
      rw [hφr] at this
      exact this.1
    · exact hsub ⟨hxN, hz1M⟩

end DifferentialGeometry.Topology
