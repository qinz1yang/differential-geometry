module

public import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry

theorem exists_contMDiffOn_componentLift {E H E' H' X M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {C : TopologicalSpace.Opens M} {s : Set X} {f : X → M}
    (hs : IsPreconnected s) (hf : ContMDiffOn I' I ∞ f s)
    {x₀ : X} (hx₀ : x₀ ∈ s) (hC : (C : Set M) = connectedComponent (f x₀)) :
    ∃ f' : X → C, (∀ x ∈ s, (f' x : M) = f x) ∧ ContMDiffOn I' I ∞ f' s := by
  classical
  have hsub : f '' s ⊆ connectedComponent (f x₀) :=
    (hs.image f hf.continuousOn).subset_connectedComponent ⟨x₀, hx₀, rfl⟩
  let f' : X → C := fun x =>
    if hx : x ∈ s then ⟨f x, by
      change f x ∈ (C : Set M)
      rw [hC]
      exact hsub ⟨x, hx, rfl⟩⟩
    else ⟨f x₀, by
      change f x₀ ∈ (C : Set M)
      rw [hC]
      exact mem_connectedComponent⟩
  refine ⟨f', ?_, ?_⟩
  · intro x hx
    simp [f', hx]
  · have hval : ContMDiffOn I' I ∞ (fun x => (f' x : M)) s := by
      refine hf.congr ?_
      intro x hx
      simp [f', hx]
    exact (DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff C f' s).mp hval

end DifferentialGeometry
