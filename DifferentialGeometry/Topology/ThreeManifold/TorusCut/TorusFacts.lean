module

public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace DifferentialGeometry.Topology

theorem nonempty_torus : Nonempty Torus := ⟨(1, 1)⟩

theorem infinite_fundamentalGroup_torus : Infinite (FundamentalGroup Torus (1, 1)) := by
  have : Infinite (Multiplicative ℤ × Multiplicative ℤ) :=
    Infinite.of_injective (fun n : ℤ => (Multiplicative.ofAdd n, (1 : Multiplicative ℤ)))
      fun a b h => Multiplicative.ofAdd.injective (congrArg Prod.fst h)
  exact Infinite.of_injective _ torusFundamentalGroup.symm.injective

end DifferentialGeometry.Topology
