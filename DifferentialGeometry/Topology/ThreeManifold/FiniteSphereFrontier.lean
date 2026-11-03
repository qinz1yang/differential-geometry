module

public import Mathlib.Topology.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.SetNotation
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Filter.Basic

@[expose] public section

open Set Function

namespace DifferentialGeometry.Topology.ThreeManifold

theorem exists_frontier_reduction_of_cap_filling
    {M : Type*} [TopologicalSpace M]
    {ι : Type*} (alive : Finset ι) (sphere : ι → Set M)
    (hsphere_closed : ∀ j ∈ alive, IsClosed (sphere j))
    (hdisjoint : (alive : Set ι).Pairwise (Disjoint on sphere))
    (i : ι) (hi : i ∈ alive) {U : Set M}
    {W : Set M} (hcompact : IsCompact W)
    (hfront : frontier W = ⋃ j ∈ alive, sphere j)
    (hcap : ∀ R : Set M, IsClosed R → frontier W = sphere i ∪ R →
      Disjoint (sphere i) R →
      ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
        frontier K = sphere i ∧ K ⊆ interior U ∧
        (W ⊆ K ∨ K ∩ W = sphere i ∧ closure (interior (W ∪ K)) = W ∪ K ∧
          frontier (W ∪ K) = R ∧ sphere i ⊆ interior (W ∪ K))) :
    ∃ V K : Set M, ∃ next : Finset ι,
      IsCompact V ∧ closure (interior V) = V ∧ W ⊆ V ∧
      IsCompact K ∧ closure (interior K) = K ∧ K ⊆ interior U ∧
      frontier K = sphere i ∧
      frontier V = ⋃ j ∈ next, sphere j ∧
      next ⊆ alive ∧ next.card ≤ alive.card ∧
      (1 < alive.card → next.card < alive.card) ∧
      ((V = K ∧ next = {i}) ∨
        (V = W ∪ K ∧ (next : Set ι) = (alive : Set ι) \ {i} ∧
          K ∩ W = sphere i ∧ sphere i ⊆ interior V ∧ next.card < alive.card)) := by
  classical
  let R : Set M := ⋃ j ∈ alive.erase i, sphere j
  have hRclosed : IsClosed R := by
    apply Set.Finite.isClosed_biUnion (alive.erase i).finite_toSet
    intro j hj
    exact hsphere_closed j (Finset.mem_of_mem_erase hj)
  have hfront' : frontier W = sphere i ∪ R := by
    rw [hfront]
    ext x
    simp only [R, mem_union, mem_iUnion, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, hx⟩
      by_cases hji : j = i
      · subst j
        exact Or.inl hx
      · exact Or.inr ⟨j, ⟨hji, hj⟩, hx⟩
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact ⟨i, hi, hx⟩
      · exact ⟨j, hj.2, hx⟩
  have hdis : Disjoint (sphere i) R := by
    apply disjoint_iUnion_right.mpr
    intro j
    apply disjoint_iUnion_right.mpr
    intro hj
    exact hdisjoint hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  obtain ⟨K, hK, hKr, hKf, hKin, hcases⟩ := hcap R hRclosed hfront' hdis
  rcases hcases with hsub | ⟨hinter, hreg, hfrontV, hfill⟩
  · refine ⟨K, K, {i}, hK, hKr, hsub, hK, hKr, hKin, hKf, ?_, ?_, ?_, ?_,
      Or.inl ⟨rfl, rfl⟩⟩
    · simpa using hKf
    · exact Finset.singleton_subset_iff.mpr hi
    · simpa only [Finset.card_singleton] using Finset.one_le_card.mpr ⟨i, hi⟩
    · simpa only [Finset.card_singleton] using fun h : 1 < alive.card => h
  · have hlt : (alive.erase i).card < alive.card := Finset.card_erase_lt_of_mem hi
    refine ⟨W ∪ K, K, alive.erase i, hcompact.union hK, hreg, subset_union_left,
      hK, hKr, hKin, hKf, hfrontV, Finset.erase_subset _ _, hlt.le, fun _ => hlt,
      Or.inr ⟨rfl, by ext j; simp [and_comm], hinter, hfill, hlt⟩⟩

end DifferentialGeometry.Topology.ThreeManifold
