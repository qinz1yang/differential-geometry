module

public import Mathlib.Data.Fin.Basic
public import DifferentialGeometry.Topology.Connected.Frontier

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem subset_of_frontier_subset_of_closure_interior_eq
    {X : Type*} [TopologicalSpace X] {W U : Set X}
    (hU : IsClosed U) (hW : closure (interior W) = W)
    (hcW : IsPreconnected (interior W)) (hfrontier : frontier U ⊆ frontier W)
    (hmeet : (interior W ∩ interior U).Nonempty) : W ⊆ U := by
  have hdisj : Disjoint (interior W) (frontier U) :=
    disjoint_interior_frontier.mono_right hfrontier
  have hsubset := subset_interior_of_isPreconnected_of_disjoint_frontier hcW hdisj hmeet
  rw [← hW]
  exact (closure_mono (hsubset.trans interior_subset)).trans_eq hU.closure_eq

theorem subset_iUnion_of_frontier_sections
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (A : Fin n → Set X) (S : Fin (n + 1) → Set X) {W : Set X}
    (hA : ∀ i, IsClosed (A i))
    (hsections : ∀ i, frontier (A i) ⊆ S i.castSucc ∪ S i.succ)
    (hinternal : ∀ j, j ≠ 0 → j ≠ Fin.last n → S j ⊆ interior (⋃ i, A i))
    (hfirst : S 0 ⊆ frontier W) (hlast : S (Fin.last n) ⊆ frontier W)
    (hW : closure (interior W) = W) (hcW : IsPreconnected (interior W))
    (hmeet : (interior W ∩ interior (⋃ i, A i)).Nonempty) : W ⊆ ⋃ i, A i := by
  have hclosed : IsClosed (⋃ i, A i) := isClosed_iUnion_of_finite hA
  apply subset_of_frontier_subset_of_closure_interior_eq hclosed hW hcW _ hmeet
  intro x hx
  have hsection (j : Fin (n + 1)) (hj : x ∈ S j) : x ∈ frontier W := by
    by_cases hzero : j = 0
    · exact hfirst (hzero ▸ hj)
    by_cases hlast' : j = Fin.last n
    · exact hlast (hlast' ▸ hj)
    exact False.elim (hx.2 (hinternal j hzero hlast' hj))
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hclosed.frontier_subset hx)
  have hfi : x ∈ frontier (A i) := by
    refine ⟨subset_closure hi, ?_⟩
    intro hint
    exact hx.2 (interior_mono (subset_iUnion A i) hint)
  exact (hsections i hfi).elim (hsection i.castSucc) (hsection i.succ)



theorem frontier_eq_union_interfaces_of_closed_cover {X : Type*} [TopologicalSpace X]
    {W U₁ U₂ U₃ A C : Set X} (hcover : U₁ ∪ U₂ ∪ U₃ = W)
    (h₁ : IsClosed U₁) (h₂ : IsClosed U₂) (h₃ : IsClosed U₃)
    (h₁₂ : U₁ ∩ U₂ = A) (h₂₃ : U₂ ∩ U₃ = C)
    (hA : A ⊆ frontier U₂) (hC : C ⊆ frontier U₂) :
    frontier U₂ = (U₂ ∩ frontier W) ∪ A ∪ C := by
  have hU₂W : U₂ ⊆ W := by
    intro x hx
    rw [← hcover]
    exact Or.inl (Or.inr hx)
  apply Subset.antisymm
  · intro x hx
    have hxU₂ : x ∈ U₂ := h₂.frontier_subset hx
    by_cases hxW : x ∈ frontier W
    · exact Or.inl (Or.inl ⟨hxU₂, hxW⟩)
    by_cases hxA : x ∈ A
    · exact Or.inl (Or.inr hxA)
    by_cases hxC : x ∈ C
    · exact Or.inr hxC
    exfalso
    have hxint : x ∈ interior W := by
      by_contra hxint
      exact hxW ((mem_frontier_iff_notMem_interior (hU₂W hxU₂)).mpr hxint)
    have hxU₁ : x ∉ U₁ := fun h => hxA (h₁₂ ▸ ⟨h, hxU₂⟩)
    have hxU₃ : x ∉ U₃ := fun h => hxC (h₂₃ ▸ ⟨hxU₂, h⟩)
    have hopen : IsOpen (interior W ∩ (U₁ ∪ U₃)ᶜ) :=
      isOpen_interior.inter (h₁.union h₃).isOpen_compl
    have hmem : x ∈ interior W ∩ (U₁ ∪ U₃)ᶜ := by
      refine ⟨hxint, ?_⟩
      simp only [mem_compl_iff, mem_union, not_or]
      exact ⟨hxU₁, hxU₃⟩
    have hsub : interior W ∩ (U₁ ∪ U₃)ᶜ ⊆ U₂ := by
      rintro y ⟨hyW, hy⟩
      simp only [mem_compl_iff, mem_union, not_or] at hy
      have hycover : y ∈ U₁ ∪ U₂ ∪ U₃ := by
        rw [hcover]
        exact interior_subset hyW
      rcases hycover with (hy₁ | hy₂) | hy₃
      · exact (hy.1 hy₁).elim
      · exact hy₂
      · exact (hy.2 hy₃).elim
    exact (mem_frontier_iff_notMem_interior hxU₂).mp hx
      (interior_maximal hsub hopen hmem)
  · refine union_subset (union_subset ?_ hA) hC
    rintro x ⟨hxU₂, hxW⟩
    refine (mem_frontier_iff_notMem_interior hxU₂).mpr ?_
    intro hxint
    exact (mem_frontier_iff_notMem_interior (hU₂W hxU₂)).mp hxW
      (interior_mono hU₂W hxint)

end DifferentialGeometry.Topology
