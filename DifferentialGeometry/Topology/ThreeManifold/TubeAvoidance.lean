module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import DifferentialGeometry.Topology.Compactness.UniformAvoidance

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

theorem exists_collar_disjoint_of_compact_disjoint {M : ClosedOrientedManifold.{u} 3}
    (T : SphericalTubeSystem M)
    (Φ : PartialDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (Torus × ℝ) M.Carrier ∞)
    (hzero : ∀ τ, (τ, 0) ∈ Φ.source)
    (hdisj : ∀ a q τ, T.tube a q ≠ Φ (τ, 0)) :
    ∃ ε > 0, ∀ τ s, |s| < ε → ∀ a q, T.tube a q ≠ Φ (τ, s) := by
  set Z : Set M.Carrier := ⋃ a, range (T.tube a)
  have hZ : IsClosed Z := (isCompact_iUnion fun a => isCompact_range (T.tube a).continuous).isClosed
  set n : Set (Torus × ℝ) := Φ.source ∩ Φ ⁻¹' Zᶜ
  have hn : IsOpen n := Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    Φ.open_source hZ.isOpen_compl
  have hsub : (univ : Set Torus) ×ˢ ({0} : Set ℝ) ⊆ n := by
    rintro ⟨τ, s⟩ ⟨-, hs⟩
    simp only [mem_singleton_iff] at hs
    subst hs
    refine ⟨hzero τ, ?_⟩
    simp only [mem_preimage, mem_compl_iff, Z, mem_iUnion, mem_range, not_exists]
    exact fun a q => hdisj a q τ
  obtain ⟨ε, hε, hav⟩ :=
    exists_pos_forall_ne_of_compact
      (f := fun p : Torus × ℝ => p) continuous_id hn.isClosed_compl
      (fun τ => by simpa using hsub ⟨mem_univ τ, by simp⟩)
  refine ⟨ε, hε, fun τ s hs a q he => ?_⟩
  have hmem : (τ, s) ∈ n := by
    by_contra hnot
    exact hav τ s hs hnot
  exact hmem.2 (mem_iUnion.mpr ⟨a, q, he⟩)

end DifferentialGeometry.Topology
