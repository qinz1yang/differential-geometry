module

public import DifferentialGeometry.Topology.Exhaustion

@[expose] public section

set_option autoImplicit false
universe u

namespace DifferentialGeometry.CheegerGromovCompactness

theorem ExhaustsByOpen.univ (M : Type u) [TopologicalSpace M] :
    ExhaustsByOpen (fun _ : ℕ => (Set.univ : Set M)) where
  isOpen := fun _ => isOpen_univ
  mono_step := fun _ => Set.subset_univ _
  subset := fun _K _ => ⟨0, fun _ _ => Set.subset_univ _⟩

end DifferentialGeometry.CheegerGromovCompactness
