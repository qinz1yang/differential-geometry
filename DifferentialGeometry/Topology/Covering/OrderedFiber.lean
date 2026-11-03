module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.Covering.FiniteOrderedFiber

@[expose] public section

noncomputable section
open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology.Covering

theorem injective_of_continuous_fiber_separating_map
    {E X L : Type*} [TopologicalSpace E] [CompactSpace E] [PathConnectedSpace E]
    [TopologicalSpace X] [LinearOrder L] [TopologicalSpace L] [OrderClosedTopology L]
    {f : E → X} (hf : IsCoveringMap f) (g : E → L) (hg : Continuous g)
    (hsep : Function.Injective (fun e ↦ (f e, g e))) : Function.Injective f := by
  obtain ⟨e₀, -, hmin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set E).Nonempty) hg.continuousOn
  have hle (x y : E) (hxy : f x = f y) : g x ≤ g y :=
    le_of_same_fiber_of_isMinOn_fiber hf hg hsep
      (fun z _ => hmin (mem_univ z)) hxy
  intro x y hxy
  exact hsep (Prod.ext hxy (le_antisymm (hle x y hxy) (hle y x hxy.symm)))

end DifferentialGeometry.Topology.Covering
