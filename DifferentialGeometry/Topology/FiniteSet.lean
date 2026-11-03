module

public import Mathlib.Topology.Separation.Basic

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

end Finite
end Set
