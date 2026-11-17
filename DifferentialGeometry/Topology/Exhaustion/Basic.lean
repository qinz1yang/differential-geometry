module

public import DifferentialGeometry.Topology.Exhaustion

@[expose] public section

set_option autoImplicit false

universe u

namespace DifferentialGeometry
namespace CheegerGromovCompactness

namespace ExhaustsByOpen

theorem iUnion_eq_univ {M : Type u} [TopologicalSpace M]
    {U : Nat -> Set M} (hU : ExhaustsByOpen U) :
    (⋃ k : Nat, U k) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨k, hk⟩ := hU.subset {x} isCompact_singleton
  exact Set.mem_iUnion.mpr ⟨k, hk k le_rfl (Set.mem_singleton x)⟩

theorem exists_not_subset {M : Type u} [TopologicalSpace M]
    {U : Nat -> Set M} (hU : ExhaustsByOpen U)
    {S : Set M} (hS : S ≠ Set.univ) : exists k : Nat, ¬ U k ⊆ S := by
  by_contra hcon
  have hsub : Set.univ ⊆ S := by
    rw [← hU.iUnion_eq_univ]
    exact Set.iUnion_subset fun k => not_not.mp (not_exists.mp hcon k)
  exact hS (Set.eq_univ_of_univ_subset hsub)

end ExhaustsByOpen

end CheegerGromovCompactness
end DifferentialGeometry
