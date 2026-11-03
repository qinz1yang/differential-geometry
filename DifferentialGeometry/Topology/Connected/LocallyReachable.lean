module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Connected.Basic

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace SimpleGraph

theorem reachable_of_locally_reachable {X V : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (G : SimpleGraph V) (f : X → V)
    (hloc : ∀ x, ∃ O ∈ 𝓝 x, ∀ y ∈ O, G.Reachable (f x) (f y)) :
    ∀ x y, G.Reachable (f x) (f y) := by
  intro x y
  let S : Set X := {z | G.Reachable (f x) (f z)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨O, hO, hOloc⟩ := hloc z
    refine Filter.mem_of_superset hO ?_
    intro w hw
    exact hz.trans (hOloc w hw)
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨O, hO, hOloc⟩ := hloc z
    refine Filter.mem_of_superset hO ?_
    intro w hw hwS
    exact hz (hwS.trans (hOloc w hw).symm)
  have hcover : (univ : Set X) ⊆ S ∪ Sᶜ := by
    intro z _
    simp
  rcases (isPreconnected_univ (α := X)).subset_or_subset hS_open hSc_open
      disjoint_compl_right hcover with h | h
  · exact h (mem_univ y)
  · exact (h (mem_univ x) SimpleGraph.Reachable.rfl).elim

end SimpleGraph
