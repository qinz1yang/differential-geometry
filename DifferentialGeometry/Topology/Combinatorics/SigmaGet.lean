module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Pairwise

@[expose] public section

namespace DifferentialGeometry.Topology.Combinatorics

theorem bijective_sigma_get_of_nodup_of_pairwise_disjoint {α β : Type*} [Finite α]
    (assign : β → α) (factors : α → List β)
    (hnodup : ∀ a, (factors a).Nodup)
    (hmem : ∀ b, b ∈ factors (assign b))
    (hdisjoint : Pairwise fun a a' => List.Disjoint (factors a) (factors a')) :
    Function.Bijective fun x : (Σ a, Fin (factors a).length) => (factors x.1).get x.2 := by
  classical
  let index (b : β) : Fin (factors (assign b)).length :=
    Classical.choose (List.get_of_mem (hmem b))
  have index_get (b : β) : (factors (assign b)).get (index b) = b :=
    Classical.choose_spec (List.get_of_mem (hmem b))
  let inv (b : β) : (Σ a, Fin (factors a).length) := ⟨assign b, index b⟩
  have inv_get (b : β) : (factors (inv b).1).get (inv b).2 = b := index_get b
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    change (factors a).get i = (factors b).get j at h
    let c := (factors a).get i
    have hca : c ∈ factors a := List.get_mem _ _
    have hcb : c ∈ factors b := by
      have hbmem := List.get_mem (factors b) j
      rw [← h] at hbmem
      simpa [c] using hbmem
    have hassign_a : assign c = a := by
      apply hdisjoint.eq
      intro hdis
      exact (List.disjoint_left.mp hdis) (hmem c) hca
    have hassign_b : assign c = b := by
      apply hdisjoint.eq
      intro hdis
      exact (List.disjoint_left.mp hdis) (hmem c) hcb
    have hab : a = b := hassign_a.symm.trans hassign_b
    clear hassign_a hassign_b
    subst b
    have hij : i = j := (hnodup a).injective_get h
    subst j
    rfl
  · intro b
    exact ⟨inv b, inv_get b⟩

end DifferentialGeometry.Topology.Combinatorics
