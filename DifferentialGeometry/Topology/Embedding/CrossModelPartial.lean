module

public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Same

variable {E' G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G]
  {J : ModelWithCorners ℝ E' G} {N₀ N : Type*} [TopologicalSpace N₀] [ChartedSpace G N₀]
  [TopologicalSpace N] [ChartedSpace G N]

theorem IsImmersionAtOfComplement.partialDiffeomorph_comp [IsManifold J ∞ N]
    {f : M → N₀} {x : M} (hf : IsImmersionAtOfComplement F I J ∞ f x)
    (Θ : PartialDiffeomorph J J N₀ N ∞) (hsrc : ∀ y, f y ∈ Θ.source) :
    IsImmersionAtOfComplement F I J ∞ (Θ ∘ f) x := by
  let ψ := Θ.symm.trans (chartPartialDiffeomorph hf.codChart hf.codChart_mem_maximalAtlas)
  have hleft : ∀ y, Θ.symm (Θ (f y)) = f y := fun y => Θ.left_inv (hsrc y)
  have hψ : ∀ y, f y ∈ hf.codChart.source → Θ (f y) ∈ ψ.source := by
    intro y hy
    refine ⟨Θ.map_source (hsrc y), ?_⟩
    change Θ.symm (Θ (f y)) ∈ hf.codChart.source
    rw [hleft]
    exact hy
  apply IsImmersionAtOfComplement.mk_of_charts hf.equiv hf.domChart ψ.toOpenPartialHomeomorph
    hf.mem_domChart_source (hψ x hf.mem_codChart_source) hf.domChart_mem_maximalAtlas
    ψ.mem_maximalAtlas (fun y hy => hψ y (hf.source_subset_preimage_source hy))
  intro u hu
  change J (hf.codChart (Θ.symm (Θ (f ((hf.domChart.extend I).symm u))))) = hf.equiv (u, 0)
  rw [hleft]
  exact hf.writtenInCharts hu

theorem IsImmersion.partialDiffeomorph_comp [IsManifold J ∞ N] {f : M → N₀}
    (hf : IsImmersion I J ∞ f) (Θ : PartialDiffeomorph J J N₀ N ∞)
    (hsrc : ∀ y, f y ∈ Θ.source) : IsImmersion I J ∞ (Θ ∘ f) := by
  obtain ⟨F, hFg, hFs, hF⟩ := hf
  let _ := hFg
  let _ := hFs
  exact IsImmersionOfComplement.isImmersion
    (fun x => (hF x).partialDiffeomorph_comp Θ hsrc)

end Same

section HalfSpace

variable {n : ℕ} [NeZero n]
  {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]

theorem IsImmersionAtOfComplement.partialDiffeomorph_comp_toHalfSpace [IsManifold I ∞ M]
    [IsManifold (𝓡∂ n) ∞ N] (s₀ : E) (hs₀ : s₀ ≠ 0)
    (hs₀I : ∀ v, v + s₀ ∈ range I ↔ v ∈ range I) {f : M → N₀} {x : M}
    (hf : IsImmersionAtOfComplement F I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f x)
    (Θ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) N₀ N ∞)
    (hsrc : ∀ y, f y ∈ Θ.source) :
    IsImmersionAtOfComplement F I (𝓡∂ n) ∞ (Θ ∘ f) x := by
  let β := Θ.symm.trans (chartPartialDiffeomorph hf.codChart hf.codChart_mem_maximalAtlas)
  have hleft : ∀ y, Θ.symm (Θ (f y)) = f y := fun y => Θ.left_inv (hsrc y)
  refine isImmersionAtOfComplement_halfSpace_of_affine s₀ hs₀ hs₀I hf.domChart
    hf.domChart_mem_maximalAtlas hf.mem_domChart_source β ?_ hf.equiv 0 ?_
  · intro y hy
    refine ⟨Θ.map_source (hsrc y), ?_⟩
    change Θ.symm (Θ (f y)) ∈ hf.codChart.source
    rw [hleft]
    exact hf.source_subset_preimage_source hy
  · intro u hu
    change hf.codChart (Θ.symm (Θ (f ((hf.domChart.extend I).symm u)))) = hf.equiv (u, 0) + 0
    rw [hleft, add_zero]
    exact hf.writtenInCharts hu

theorem IsImmersion.partialDiffeomorph_comp_toHalfSpace [IsManifold I ∞ M]
    [IsManifold (𝓡∂ n) ∞ N] (s₀ : E) (hs₀ : s₀ ≠ 0)
    (hs₀I : ∀ v, v + s₀ ∈ range I ↔ v ∈ range I) {f : M → N₀}
    (hf : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)
    (Θ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) N₀ N ∞)
    (hsrc : ∀ y, f y ∈ Θ.source) : IsImmersion I (𝓡∂ n) ∞ (Θ ∘ f) := by
  obtain ⟨F, hFg, hFs, hF⟩ := hf
  let _ := hFg
  let _ := hFs
  exact IsImmersionOfComplement.isImmersion
    (fun x => (hF x).partialDiffeomorph_comp_toHalfSpace s₀ hs₀ hs₀I Θ hsrc)

end HalfSpace

end Manifold
