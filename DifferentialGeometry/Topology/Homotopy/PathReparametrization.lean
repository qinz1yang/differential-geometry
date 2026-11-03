module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.Path

theorem source_homotopic_of_injective_of_range_subset
    {Q : Type*} [TopologicalSpace Q] [T2Space Q] {p q : Q}
    {P₀ P₁ : _root_.Path p q} (hP₀ : Function.Injective ⇑P₀)
    (hP₁ : Set.range ⇑P₁ ⊆ Set.range ⇑P₀) : P₁.Homotopic P₀ := by
  have hemb : Topology.IsEmbedding ⇑P₀ :=
    (P₀.continuous.isClosedEmbedding hP₀).toIsEmbedding
  have hmem : ∀ t : unitInterval, P₁ t ∈ Set.range ⇑P₀ := by
    intro t
    exact hP₁ (Set.mem_range_self t)
  obtain ⟨φ, hcont, hzero, hone, happ⟩ :
      ∃ φ : unitInterval → unitInterval, Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
        ∀ t, P₀ (φ t) = P₁ t := by
    refine ⟨fun t => hemb.toHomeomorph.symm ⟨P₁ t, hmem t⟩,
      hemb.toHomeomorph.symm.continuous.comp (P₁.continuous.subtype_mk hmem), ?_, ?_, ?_⟩
    · change hemb.toHomeomorph.symm ⟨P₁ 0, hmem 0⟩ = 0
      have hval : (⟨P₁ 0, hmem 0⟩ : Set.range ⇑P₀) = ⟨P₀ 0, Set.mem_range_self 0⟩ :=
        Subtype.ext (P₁.source.trans P₀.source.symm)
      rw [hval]
      exact hemb.toHomeomorph_symm_apply 0
    · change hemb.toHomeomorph.symm ⟨P₁ 1, hmem 1⟩ = 1
      have hval : (⟨P₁ 1, hmem 1⟩ : Set.range ⇑P₀) = ⟨P₀ 1, Set.mem_range_self 1⟩ :=
        Subtype.ext (P₁.target.trans P₀.target.symm)
      rw [hval]
      exact hemb.toHomeomorph_symm_apply 1
    · intro t
      change P₀ (hemb.toHomeomorph.symm ⟨P₁ t, hmem t⟩) = P₁ t
      obtain ⟨s, hs⟩ := hmem t
      have hval : (⟨P₁ t, hmem t⟩ : Set.range ⇑P₀) = ⟨P₀ s, Set.mem_range_self s⟩ :=
        Subtype.ext hs.symm
      rw [hval, hemb.toHomeomorph_symm_apply s]
      exact hs
  have hre : P₀.reparam φ hcont hzero hone = P₁ := by
    ext t
    exact happ t
  have hhom : P₀.Homotopic (P₀.reparam φ hcont hzero hone) :=
    ⟨Path.Homotopy.reparam P₀ φ hcont hzero hone⟩
  rw [hre] at hhom
  exact hhom.symm

end DifferentialGeometry.Topology.Path
