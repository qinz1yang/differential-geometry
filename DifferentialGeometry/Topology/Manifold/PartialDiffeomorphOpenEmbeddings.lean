module

public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem exists_partialDiffeomorph_of_open_embeddings
    {E H X M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [Nonempty X]
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H N]
    (f : X → M) (g : X → N)
    (hf : IsLocalDiffeomorph I I ∞ f) (hg : IsLocalDiffeomorph I I ∞ g)
    (hfi : Function.Injective f) (hgi : Function.Injective g) :
    ∃ ψ : PartialDiffeomorph I I M N ∞,
      ψ.source = range f ∧ ψ.target = range g ∧ ∀ x, ψ (f x) = g x := by
  let e₁ := diffeomorphOntoImage f hf hfi
  let e₂ := diffeomorphOntoImage g hg hgi
  let x₀ : X := Classical.arbitrary X
  let i₁ := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I hf.image ⟨e₁ x₀⟩
  let i₂ := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I hg.image ⟨e₂ x₀⟩
  let ψ := (i₁.symm.trans (e₁.symm.trans e₂).toPartialDiffeomorph).trans i₂
  have h1 : i₁.target = (hf.image : Set M) :=
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target _ _ _
  have h2 : i₂.target = (hg.image : Set N) :=
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target _ _ _
  have hs : ψ.source = (hf.image : Set M) := by
    ext x
    change ((x ∈ i₁.target ∧ i₁.symm x ∈ (univ : Set hf.image)) ∧
      (e₁.symm.trans e₂) (i₁.symm x) ∈ (univ : Set hg.image)) ↔ x ∈ hf.image
    simp only [mem_univ, and_true, h1]
    rfl
  have ht : ψ.target = (hg.image : Set N) := by
    ext y
    change (y ∈ i₂.target ∧
      i₂.symm y ∈ (i₁.symm.trans (e₁.symm.trans e₂).toPartialDiffeomorph).target) ↔
        y ∈ hg.image
    constructor
    · rintro ⟨h, -⟩
      rwa [h2] at h
    · intro hy
      refine ⟨by rwa [h2], ?_⟩
      change (i₂.symm y ∈ (e₁.symm.trans e₂).toPartialDiffeomorph.target ∧
        (e₁.symm.trans e₂).toPartialDiffeomorph.symm (i₂.symm y) ∈ i₁.symm.target)
      exact ⟨trivial, trivial⟩
  have hv : ∀ x, ψ (f x) = g x := by
    intro x
    have hfx : f x ∈ hf.image := ⟨x, rfl⟩
    have hi : i₁.symm (f x) = ⟨f x, hfx⟩ :=
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply _ _ _ hfx
    change (e₂ (e₁.symm (i₁.symm (f x))) : N) = g x
    rw [hi]
    have : e₁ x = ⟨f x, hfx⟩ := rfl
    rw [← this, Diffeomorph.symm_apply_apply]
    rfl
  exact ⟨ψ, by rw [hs]; rfl, by rw [ht]; rfl, hv⟩

end DifferentialGeometry.Topology.Manifold
