module

public import Mathlib.Topology.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false

open Set Function

namespace DifferentialGeometry.Topology

theorem exists_pairwise_disjoint_open_nhds {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [Finite ι] {K : ι → Set X} (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Disjoint on K)) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i)) ∧ (∀ i, K i ⊆ O i) ∧ Pairwise (Disjoint on O) := by
  classical
  have hsep : ∀ i j, i ≠ j → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ K j ⊆ V ∧
      Disjoint U V := fun i j hij =>
    SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
  choose! U V hU hV hKU hKV hUV using hsep
  refine ⟨fun i => ⋂ j, ⋂ (_ : j ≠ i), U i j ∩ V j i, ?_, ?_, ?_⟩
  · intro i
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hji =>
      (hU i j (Ne.symm hji)).inter (hV j i hji)
  · intro i
    exact subset_iInter fun j => subset_iInter fun hji =>
      subset_inter (hKU i j (Ne.symm hji)) (hKV j i hji)
  · intro i j hij
    refine Disjoint.mono ?_ ?_ (hUV i j hij)
    · exact (iInter_subset _ j).trans ((iInter_subset _ (Ne.symm hij)).trans inter_subset_left)
    · exact (iInter_subset _ i).trans ((iInter_subset _ hij).trans inter_subset_right)

end DifferentialGeometry.Topology
