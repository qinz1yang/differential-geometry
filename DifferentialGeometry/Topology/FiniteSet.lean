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

end Finite
end Set
