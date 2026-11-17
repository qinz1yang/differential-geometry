module

public import DifferentialGeometry.Topology.ClosedUnion
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Set Function

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

theorem subset_of_subset_union_closed {U A T : Set X} (hU : IsOpen U) (hA : IsClosed A)
    (hsub : U ⊆ A ∪ T) (hT : Disjoint U (interior T)) : U ⊆ A := by
  let V := U \ A
  have hVsub : V ⊆ T := by
    intro x hx
    simpa using (hsub hx.1).resolve_left hx.2
  have hVempty : V = ∅ := by
    refine eq_empty_of_subset_iUnion_of_isOpen_sdiff (F := fun _ : Unit => T)
      (hU.sdiff hA) ?_ ?_ ?_
    · intro x hx
      simpa using hVsub hx
    · intro _
      rw [sdiff_eq_empty.mpr hVsub]
      exact isOpen_empty
    · intro _
      exact hT.mono_left sdiff_subset
  intro x hx
  by_contra hxA
  have hxV : x ∈ V := ⟨hx, hxA⟩
  rw [hVempty] at hxV
  exact hxV

theorem eq_empty_of_subset_disjoint_interior {U A : Set X} (hU : IsOpen U) (hsub : U ⊆ A)
    (hA : Disjoint U (interior A)) : U = ∅ := by
  have hdiff : U \ A = ∅ := sdiff_eq_empty.mpr hsub
  refine eq_empty_of_subset_iUnion_of_isOpen_sdiff (F := fun _ : Unit => A) hU ?_ ?_ ?_
  · intro x hx
    simpa using hsub hx
  · intro _
    rw [hdiff]
    exact isOpen_empty
  · intro _
    simpa using hA

theorem eq_empty_of_subset_biUnion_closed {ι : Type*} (F : ι → Set X)
    (hF : ∀ i, IsClosed (F i)) (s : Finset ι) :
    ∀ U : Set X, IsOpen U → U ⊆ ⋃ i ∈ s, F i → (∀ i ∈ s, Disjoint U (interior (F i))) →
      U = ∅ := by
  intro U hU hsub hdis
  classical
  let G : {i // i ∈ s} → Set X := fun i => F i
  have hG : ∀ i, IsClosed (G i) := fun i => hF i
  have hsub' : U ⊆ ⋃ i, G i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hsub hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  have hdis' : ∀ i, Disjoint U (interior (G i)) := fun i => hdis i i.2
  exact eq_empty_of_subset_iUnion_closed_of_disjoint_interiors (F := G) hG hU hsub' hdis'

theorem eq_empty_of_subset_iUnion_closed {ι : Type*} [Finite ι] (F : ι → Set X)
    (hF : ∀ i, IsClosed (F i)) {U : Set X} (hU : IsOpen U) (hsub : U ⊆ ⋃ i, F i)
    (hdis : ∀ i, Disjoint U (interior (F i))) : U = ∅ := by
  exact eq_empty_of_subset_iUnion_closed_of_disjoint_interiors hF hU hsub hdis

theorem eq_empty_of_subset_union_three {U A B G : Set X} (hU : IsOpen U) (hA : IsClosed A)
    (hB : IsClosed B) (hsub : U ⊆ A ∪ B ∪ G) (hdA : Disjoint U (interior A))
    (hdB : Disjoint U (interior B)) (hdG : Disjoint U (interior G)) : U = ∅ := by
  let F : Fin 2 → Set X := ![A, B]
  have hF : ∀ i, IsClosed (F i) := by
    intro i
    fin_cases i
    · simpa [F] using hA
    · simpa [F] using hB
  have hAB : U ⊆ A ∪ B :=
    subset_of_subset_union_closed hU (hA.union hB) hsub hdG
  have hsub' : U ⊆ ⋃ i, F i := by
    intro x hx
    rcases hAB hx with hxA | hxB
    · exact mem_iUnion.2 ⟨0, by simpa [F] using hxA⟩
    · exact mem_iUnion.2 ⟨1, by simpa [F] using hxB⟩
  have hdis' : ∀ i, Disjoint U (interior (F i)) := by
    intro i
    fin_cases i
    · simpa [F] using hdA
    · simpa [F] using hdB
  exact eq_empty_of_subset_iUnion_closed_of_disjoint_interiors (F := F) hF hU hsub' hdis'

end DifferentialGeometry.Topology
