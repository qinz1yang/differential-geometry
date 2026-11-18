module

public import Mathlib.Topology.Separation.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

open scoped Topology

namespace Set
namespace Finite

theorem eventually_nhdsWithin_ne_notMem {X : Type*} [TopologicalSpace X] [T1Space X]
    {F : Set X} (hF : F.Finite) (x : X) : ∀ᶠ y in 𝓝[≠] x, y ∉ F := by
  rw [eventually_nhdsWithin_iff]
  have hopen : IsOpen (F \ {x})ᶜ := hF.sdiff.isClosed.isOpen_compl
  have hx : x ∈ (F \ {x})ᶜ := fun h => h.2 rfl
  filter_upwards [hopen.mem_nhds hx] with y hy hne hyF
  exact hy ⟨hyF, hne⟩

theorem ncard_subtype_le_of_imp {Y : Type*} {S : Set Y} (hS : S.Finite) {p : Y → Prop}
    {q : Y → Prop} (hpq : ∀ y ∈ S, p y → q y) :
    {i : hS.toFinset | p i}.ncard ≤ {y | y ∈ S ∧ q y}.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard ?_ (hS.subset fun _ hy => hy.1)
  rintro _ ⟨i, hi, rfl⟩
  have hiS := (Set.Finite.mem_toFinset _).mp i.2
  exact ⟨hiS, hpq i.1 hiS hi⟩


theorem card_filter_toFinset_eq_ncard {Y : Type*} {s : Set Y} (hs : s.Finite)
    (p : (y : Y) → y ∈ s → Prop) [∀ y h, Decidable (p y h)] :
    ((Finset.univ : Finset hs.toFinset).filter
        (fun j => p j.1 ((Set.Finite.mem_toFinset _).mp j.2))).card =
      {y | ∃ h : y ∈ s, p y h}.ncard := by
  have hset : {y | ∃ h : y ∈ s, p y h} = ↑(((Finset.univ : Finset hs.toFinset).filter
      (fun j => p j.1 ((Set.Finite.mem_toFinset _).mp j.2))).map
        (Function.Embedding.subtype _)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨⟨y, (Set.Finite.mem_toFinset _).mpr h⟩, hp, rfl⟩
    · rintro ⟨⟨y', hy'⟩, hp, rfl⟩
      exact ⟨_, hp⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_map]

theorem card_filter_toFinset_eq_ncard_pred {Y : Type*} {s : Set Y} (hs : s.Finite)
    (p : Y → Prop) [DecidablePred p] :
    ((Finset.univ : Finset hs.toFinset).filter (fun j => p j.1)).card =
      {y | y ∈ s ∧ p y}.ncard := by
  have h := card_filter_toFinset_eq_ncard hs (fun y _ => p y)
  have hset : {y | ∃ _ : y ∈ s, p y} = {y | y ∈ s ∧ p y} := by
    ext y
    simp only [Set.mem_ofPred_eq, exists_prop]
  rw [hset] at h
  exact h

end Finite
end Set
